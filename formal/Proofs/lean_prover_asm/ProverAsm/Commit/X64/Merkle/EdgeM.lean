module

public import ProverAsm.Commit.X64.Merkle.KCall

/-!
# `MerkleBuilder::new`'s edges into `cM`

From `cA` (no zero block) and from `cK` (the last `keccak_f`), the leaf hasher is written to the frame and
the levels counted (`lzcnt`): `edge_toM` takes such a leaf to `cM`, given the leaf hasher in the leaf's
memory; `lh_of` assembles it.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Model.Merkle

@[expose] public section

/-- `lzcnt N`. -/
def clzS : Sym := .un .clz .W64 (.var 4)

/-- The levels, `64 - lzcnt N`. -/
def levelsS : Sym := .bin .sub .W64 (.lit 64) clzS

/-- The ghosts of `cM`: `lzcnt N`, the levels and their bytes in the outer box. -/
def σM : List (Nat × Sym) := [(31, clzS), (32, levelsS), (33, .bin .shl .W32 (.un .trunc .W32 levelsS) (.lit 4))]

end

public section

theorem kOf_pow {k : Nat} : kOf (2 ^ k) = k := Nat.log2_two_pow

/-- **The levels' ghosts.** -/
theorem mf_of [Kraken.Labels] {env : Env} {nl : Nat} (h4 : (env.vars 4).toNat = nl) (hp : Pow nl) :
    MF nl (gOf σM env) := by
  obtain ⟨kk, rfl, h62⟩ := hp
  have hc : (clzS.eval env).toNat = 63 - kk := by
    show (ext .W64 (low .W64 (env.vars 4)).clz).toNat = _
    rw [low_W64, ext_W64]
    exact clz_two_pow (by omega) h4
  have hl : (levelsS.eval env).toNat = kk + 1 := by
    show (ext .W64 (low .W64 (BitVec.ofNat 64 64) - low .W64 (clzS.eval env))).toNat = _
    rw [low_W64, low_W64, ext_W64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc]; simp; omega), hc]
    simp
    omega
  refine ⟨by rw [kOf_pow]; exact hc, by rw [kOf_pow]; exact hl, ?_⟩
  show (ext .W32 (low .W32 (ext .W32 (low .W32 (levelsS.eval env))) <<<
    shiftCount .W32 (BitVec.ofNat 64 4))).toNat = _
  rw [toNat_ext, BitVec.toNat_shiftLeft, toNat_low, toNat_ext, toNat_low, kOf_pow,
    show shiftCount .W32 (BitVec.ofNat 64 4) = 4 from rfl, hl, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

/-- **The leaf hasher** from its fields. -/
theorem lh_of {d : DataMem} {p : BitVec 64} {rw dw lw : Nat}
    (hrow : UsizeAt d (p + BitVec.ofNat 64 8) (8 * rw))
    (hdir : (hasher rw dw lw).image = 8 * rw → UsizeAt d p 0 ∧
      BytesAt d (p + BitVec.ofNat 64 16) (stateBytes (zeroPrefix LeanVM.Semantics.keccakF1600 (zbOf dw lw))))
    (hstg : (hasher rw dw lw).image ≠ 8 * rw → UsizeAt d p 1 ∧
      UsizeAt d (p + BitVec.ofNat 64 16) (hasher rw dw lw).image ∧
      BytesAt d (p + BitVec.ofNat 64 24) (stateBytes (zeroPrefix LeanVM.Semantics.keccakF1600 (zbOf dw lw)))) :
    LeafHasherAt d p (hasher rw dw lw) := by
  unfold LeafHasherAt
  refine ⟨hrow, ?_⟩
  by_cases h : (hasher rw dw lw).image = (hasher rw dw lw).rowBytes
  · simp only [h, ↓reduceIte]; exact hdir h
  · simp only [h, ↓reduceIte]; exact hstg h

variable [Host] {k : Nat} {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- **A leaf at `cM`** from `cA` or `cK`. -/
theorem edge_toM (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {c : Cut2}
    (hc0 : c.rs = rs0) (hcl : c.labels = labs0) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) c P g st (rtRel σ0.own)) {S1 : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) S1 st1.data) (hpc : st1.pc = Host.addrOf (k + 127))
    (hok : edgeOk2 σM c cM 6 S1 [(0, 0, 608)] = true)
    (hcov : (c.dirty ++ [(0, 0, 608)]).all (covered σM [] c cM) = true)
    (hlim : writesWithin S1 [(0, 0, 608)] = true) {σr : RtState}
    (hcm : Cm rt σ0 m0 nl σr g st.data) (hn : Nodes σ0 m0 nl σr g) (ha : Args rw dw lw)
    (hlh : LeafHasherAt st1.data.dmem (g 17 + BitVec.ofNat 64 336) (hasher rw dw lw)) :
    At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cM (fact rt σ0 m0 nl rw dw lw 3)
      (gOf σM (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  have h0 : (c.envAt k g st.data).regions[0]? = some (g 17, 616) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, hc0]
    rfl
  have hgot := gotG_of hA hcl (by rw [hc0]; rfl)
  have hreg := regs_rs0 hpre hS hA.fixed hgot hc0 σr
  have hf1 : RtF rt σ0 m0 σr st1.data.dmem :=
    rtf_walk hcm.rtf hA.wf hm hlim (fun q hq b sz hbq => by
      simp only [List.mem_singleton] at hq
      subst hq
      rw [h0] at hbq
      simp only [Option.some.injEq, Prod.mk.injEq] at hbq
      rw [← hbq.2]
      decide) hreg (notGot_frame hpre (by omega) hA.fixed (.inl hc0))
  have h4 : ((c.envAt k g st.data).vars 4).toNat = nl :=
    (congrArg BitVec.toNat (hA.fixed.regs .rsi)).trans (NewPre.args hpre).1
  have hP : fact rt σ0 m0 nl rw dw lw 3 (gOf σM (c.envAt k g st.data)) st1.data := by
    refine ⟨σr, ⟨⟨hf1, hm.df.trans hcm.df, hcm.pow, hcm.cut, hcm.len⟩, ⟨hn.ne, hn.al, hn.blk⟩, ha, hlh⟩, ?_⟩
    exact mf_of h4 hcm.pow
  refine hA.next (B := cM) (σ := σM) (H' := Hp Srt σ0 m0) hm hpc hok (fresh2_none (by decide)) (fun _ hq => nomatch hq) (fun _ hq => nomatch hq) ?_ hP
  intro a h
  rcases h with h | h
  · exact .inl (covered_all (fun _ _ => rfl) hcov h)
  · exact .inr h

end

end ProverAsm.Commit.X64.Merkle
