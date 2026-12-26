module

public import ProverAsm.Commit.X64.Merkle.Lvl
public meta import ProverAsm.Commit.X64.Merkle.Keep
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `MerkleBuilder::new` from `cM`

`malloc` of the counters' outer box, `16` bytes a level, to `cB`.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderNew

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wMB := run code (jumpTable code) cuts cM.i cM.S

public section

variable [Host] {k : Nat} {rt : Runtime} {S Srt lanes : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- **From `cM`**: `cB`. -/
theorem stepM (hp : Placed code k) (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S)
    (hmal : MallocSpec rt Srt) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cM (fact rt σ0 m0 nl rw dw lw 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Next k rt S Srt lanes σ0 m0 nl rw dw lw 3 g st.data) st := by
  obtain ⟨σr, hbase, hmf⟩ := hA.p
  have h0 : (cM.envAt k g st.data).regions[0]? = some (g 17, 616) := region0_of rfl
  have hb : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
  have hgot := gotG_of hA rfl rfl
  refine At2.walk hp hA wMB ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 608 := rsp_call h0 hm (by decide +kernel) hb
  have hk : KeptOff σ0.own m0.dmem st1.data.dmem := hA.kept.off.trans_kept (hm.kept_ro hA.wf)
  have hreg := regs_rs0 hpre hS hA.fixed hgot (c := cM) rfl σr
  have hrtf1 : RtF rt σ0 m0 σr st1.data.dmem :=
    rtf_walk hbase.cm.rtf hA.wf hm (lim := [(0, 0, 608)]) (by decide +kernel)
      (fun q hq b sz hbq => by
        simp only [List.mem_singleton] at hq
        subst hq
        rw [h0] at hbq
        simp only [Option.some.injEq, Prod.mk.injEq] at hbq
        rw [← hbq.2]
        decide) hreg (notGot_frame hpre (by omega) hA.fixed (.inl rfl))
  have hlh1 : LH rw dw lw g st1.data := lh_walk hm h0 (by decide +kernel) hbase.lh
  have hdf1 : st1.data.df = false := hm.df.trans hbase.cm.df
  have hrdi : st1.data.regs.get64 .rdi = (Sym.var 33).eval (cM.envAt k g st.data) :=
    hm.regs .rdi (.var 33) (by decide +kernel)
  have hspec : Spec (Kraken.Labels.label! "malloc") _ _ := hmal σr
  have hn0 : 0 < (reg st1.data .rdi).toNat := by
    have h : (reg st1.data .rdi).toNat = 16 * (kOf nl + 1) := by
      rw [show reg st1.data .rdi = _ from hrdi]
      exact hmf.2.2
    omega
  have hPc := (⟨rtPre_call hpre hS hrsp hk hrtf1, hn0, hdf1⟩ :
    RtPre rt Srt σr st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ st1.data.df = false)
  have hcall := At2.call (B := cB) (σ := []) (res := [(.rax, 30)]) (resM := []) (p := 6)
    (lim := [(0, 0, 608)]) (clim := []) (cp := []) (H' := Hp Srt σ0 m0) (P' := fact rt σ0 m0 nl rw dw lw 4)
    (Rc := fun a => σr.own a ∨ scratch st1.data Srt a ∨ (fun _ ↦ False) a ∨ (st1.data.dmem.get? a).isNone)
    hA hm hpc hspec hPc rfl (by decide +kernel)
  refine Eventually.mono (hcall ?_) fun st2 h => .inr ⟨4, _, h, ?_⟩
  · rintro st2 ⟨⟨σ', hal⟩, hdf2⟩
    have hn : (reg st1.data .rdi).toNat = 16 * (kOf nl + 1) := by
      rw [show reg st1.data .rdi = _ from hrdi]
      exact hmf.2.2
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
    have hlh2 := lh_call hpre hS hrtf1 hk hrsp hal.1 hb hlh1
    have hbase2 : ∀ σ'', RtF rt σ0 m0 σ'' st2.data.dmem → KeepsLive σr σ'' →
        Base rt σ0 m0 nl rw dw lw σ'' (gC [] [(.rax, 30)] [] (cM.envAt k g st.data) st2.data) st2.data :=
      fun σ'' hf hkeep => ⟨⟨hf, hdf2, hbase.cm.pow, hbase.cm.cut, hbase.cm.len⟩,
        ⟨hbase.nodes.ne, hbase.nodes.al, hbase.nodes.blk.keep hkeep⟩, hbase.args, hlh2⟩
    rcases hal.2 with ⟨h0', hlive⟩ | ⟨hne, hH, -, hlive⟩
    · exact ⟨σ', hbase2 σ' (rtF_post hrtf1 hk hal.1 hal.2.2 (fun _ h => h.elim) (keeps_eq hlive) (new_eq hlive)) (keeps_eq hlive), hmf, .inl h0'⟩
    · rw [hn] at hH hlive
      have hblk := blk_alloc hrtf1 hk hH (by omega) hlive
      exact ⟨σ', hbase2 σ' (rtF_post hrtf1 hk hal.1 hal.2.2 (fun _ h => h.elim) (keeps_cons hlive) (new_cons hlive hblk))
        (keeps_cons hlive), hmf, .inr ⟨hne, hblk, apart_new hH (fun _ h => h) (by omega) hrtf1
          hbase.nodes.blk.live (lenOf_pos32 hbase.cm.pow) hbase.nodes.blk.noWrap⟩⟩
  · have := W_big
    simp only [μ, phase]
    simp
    omega

end

end ProverAsm.Commit.X64.Merkle
