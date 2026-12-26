module

public import ProverAsm.Commit.X64.Merkle.Slots

/-!
# A call of `calloc` in `MerkleBuilder::new`

The levels' counters: `calloc(n, 1)` from a cut, RSP at the frame's base, reaches the cut `B` with RAX in
ghost `43`: the runtime after the call, the leaf hasher and the counters' slots kept, and the block zero or a zero block the run
allocated apart from the counters' outer box (`calloc_call`), given what `B`'s facts need of it.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle

public section

variable [Host] {k : Nat} {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- What `calloc`'s block is after the call: zero, or a zero block the run allocated, apart from the
outer box, the nodes' buffer and the counters' blocks of the levels below `j` (the words of the box). -/
@[expose] def CalAt (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) (j n : Nat) : Prop :=
  reg d .rax = 0 ∨ (Blk σ0 m0 σ (reg d .rax) n ∧ BytesAt d.dmem (reg d .rax) (List.replicate n 0) ∧
    Apart (reg d .rax) n (g 30) (16 * (kOf nl + 1)) ∧ Apart (reg d .rax) n (g 25) (32 * lenOf nl) ∧
    ∀ i < j, Apart (reg d .rax) n (NativeRustcX64.word d.dmem (g 30 + BitVec.ofNat 64 (16 * i)))
      (8 * unitsOf nl i))

omit [Host] in
/-- A level's counters, the level at most the top: at least one unit. -/
theorem units_pos_of (hp : Pow nl) {i : Nat} (hi : i ≤ kOf nl) : 0 < unitsOf nl i := by
  obtain ⟨kk, rfl, -⟩ := hp
  exact units_pos (nodes_pos (by rwa [kOf, Nat.log2_two_pow] at hi))

/-- A cover the executor checks: each range of `c` a range of `B`. -/
theorem cover_of {c B : Cut2} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {g : Nat → BitVec 64}
    {d d2 : MachineData}
    (h : (c.dirty ++ lim ++ []).all (covered σ (exOf [(.rax, 43)] []) c B) = true) (a : BitVec 64)
    (ha : InLim (c.envAt k g d) (c.dirty ++ lim ++ []) a) :
    InLim (B.envAt k (gC σ [(.rax, 43)] [] (c.envAt k g d) d2) d2) B.dirty a ∨
      Hp Srt σ0 m0 (gC σ [(.rax, 43)] [] (c.envAt k g d) d2) a :=
  .inl (covered_all (gC_gok _ _ _ _ _) h ha)

/-- **A call of `calloc(n, 1)`** from a cut reaches `B`. -/
theorem calloc_call (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S)
    (hcal : CallocSpec rt Srt) {c B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) c P g st (rtRel σ0.own))
    (h0 : (c.envAt k g st.data).regions[0]? = some (g 17, 616)) {σr : RtState}
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ROk Srt σ0 m0 σr (b + BitVec.ofNat 64 i))
    (hbox : Box σ0 m0 nl σr g) (hpow : Pow nl) (hnodes : Blk σ0 m0 σr (g 25) (32 * lenOf nl))
    {S1 : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) S1 st1.data)
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call "calloc" B.i))
    (hrsp : S1.reg .rsp = some (.ptr 0 0)) {v : Sym} (hrdi : S1.reg .rdi = some v)
    (hrsi : S1.reg .rsi = some (.lit 1)) {n : Nat} (hv : (v.eval (c.envAt k g st.data)).toNat = n)
    (hn : 0 < n) (hf1 : RtF rt σ0 m0 σr st1.data.dmem) (hdf1 : st1.data.df = false)
    (hlh1 : LH rw dw lw g st1.data) {j : Nat} (hj : j ≤ kOf nl + 1)
    (hsl : Slots σ0 m0 nl σr st1.data (g 30) (g 25) j) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [(.rax, 43)] [] c B p S1 lim [] [] = true)
    (hcov : ∀ st2 : MachineState, ∀ a, InLim (c.envAt k g st.data) (c.dirty ++ lim ++ []) a →
      InLim (B.envAt k (gC σ [(.rax, 43)] [] (c.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
        Hp Srt σ0 m0 (gC σ [(.rax, 43)] [] (c.envAt k g st.data) st2.data) a)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ (st2 : MachineState) (σ' : RtState), RtF rt σ0 m0 σ' st2.data.dmem → KeepsLive σr σ' →
      st2.data.df = false → LH rw dw lw g st2.data → Slots σ0 m0 nl σ' st2.data (g 30) (g 25) j →
      CalAt (σ0 := σ0) (m0 := m0) (nl := nl) σ' g st2.data j n →
      Fresh2 m0 st2.data (Out Srt σ0 m0) B (gC σ [(.rax, 43)] [] (c.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ [(.rax, 43)] [] (c.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ [(.rax, 43)] [] (c.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ [(.rax, 43)] [] (c.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (gC σ [(.rax, 43)] [] (c.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) B P'
        (gC σ [(.rax, 43)] [] (c.envAt k g st.data) st2.data) st2 (rtRel σ0.own)) st1 := by
  have hb : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
  have hrsp1 := rsp_call h0 hm hrsp hb
  have hk : KeptOff σ0.own m0.dmem st1.data.dmem := hA.kept.off.trans_kept (hm.kept_ro hA.wf)
  have hrdi1 : st1.data.regs.get64 .rdi = v.eval (c.envAt k g st.data) := hm.regs .rdi _ hrdi
  have hrsi1 : st1.data.regs.get64 .rsi = (Sym.lit 1).eval (c.envAt k g st.data) := hm.regs .rsi _ hrsi
  have hnn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = n := by
    rw [show reg st1.data .rdi = _ from hrdi1, show reg st1.data .rsi = _ from hrsi1, hv]
    exact Nat.mul_one _
  have hspec : Spec (Kraken.Labels.label! "calloc") _ _ := hcal σr
  have hPc := (⟨rtPre_call hpre hS hrsp1 hk hf1, by rw [hnn]; exact hn, hdf1⟩ :
    RtPre rt Srt σr st1.data ∧ 0 < (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat ∧
      st1.data.df = false)
  refine At2.call (B := B) (σ := σ) (res := [(.rax, 43)]) (resM := []) (p := p) (lim := lim) (clim := [])
    (cp := []) (H' := Hp Srt σ0 m0) (P' := P')
    (Rc := fun a => σr.own a ∨ scratch st1.data Srt a ∨ (fun _ ↦ False) a ∨ (st1.data.dmem.get? a).isNone)
    hA hm hpc hspec hPc rfl hok ?_
  rintro st2 ⟨⟨σ', hal, hz⟩, hdf2⟩
  rw [hnn] at hal hz
  obtain ⟨hrtf2, hkeep, hcal1⟩ := cal_of hf1 hk hal hz hn
  -- the block apart from the box, the nodes' buffer and the levels' counters, all live before the call
  have hcal2 : CalAt (σ0 := σ0) (m0 := m0) (nl := nl) σ' g st2.data j n := by
    have hnp : 0 < 32 * lenOf nl := lenOf_pos32 hpow
    refine hcal1.imp_right fun ⟨hblk, hz2, hap⟩ => ⟨hblk, hz2, hap _ _ hbox.blk.live (by omega) hbox.blk.noWrap,
      hap _ _ hnodes.live hnp hnodes.noWrap, fun i hi => ?_⟩
    obtain ⟨u, hu, -⟩ := hsl
    have hw := hbox.blk.noWrap
    unfold NoWrap at hw
    have hp2 : UsizeAt st2.data.dmem (g 30 + BitVec.ofNat 64 (16 * i)) (u i).toNat :=
      usizeAt_congr (hu i hi).ptr fun t ht => by
        rw [addr_add]
        exact hal.1.2.2.2.1 _ (blk_notW hpre hS hf1 hrsp1 hbox.blk (by omega))
    rw [ProverAsm.Bus.X64.word_of_usizeAt hp2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hap _ _ (hu i hi).blk.live (by have := units_pos_of hpow (i := i) (by omega); omega) (hu i hi).blk.noWrap
  obtain ⟨hfr, hali, hbd, hP⟩ := hP' st2 σ' hrtf2 hkeep hdf2 (lh_call hpre hS hf1 hk hrsp1 hal.1 hb hlh1)
    (Slots.call hpre hS hf1 hrsp1 hal.1 hkeep hbox.blk hj hsl) hcal2
  refine And.intro (callEff_rt hpre hS hal.1 hk hf1 hrsp1
      (fun r b n hr i hi => (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi)) hreg)
    (And.intro (fun c hc => by cases hc) (And.intro hfr (And.intro hali (And.intro hbd
      (And.intro (fun a h => ?_) hP)))))
  rcases h with h | h
  · exact (hcov st2 a h).imp_right .inl
  · exact .inr (.inl h)

end

end ProverAsm.Commit.X64.Merkle
