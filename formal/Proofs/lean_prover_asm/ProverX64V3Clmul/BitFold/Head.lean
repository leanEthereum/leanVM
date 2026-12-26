module

public import ProverX64V3Clmul.BitFold.CallRt
public import ProverX64V3Clmul.BitFold.Stop

/-!
# `BitFold::new`, x86v3clmul: the entry's cut

`entry_at`: the entry's cut holds at the entry, with the runtime as `NewPre` gives it (`Pe`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- No heap before the first `malloc`. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- At the entry: the runtime as the caller left it, the direction flag clear. -/
def Pe [Kraken.Labels] (c : Call) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d ↦ RtNow c c.σ [] d ∧ d.df = false

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] (c : Call) : Nat → BitVec 64 := entryG c.m0 frameSize (gotLabs gotSyms)

end

public section

/-- `n2` bytes whose bytes are none of `n` bytes', both not wrapping, are apart from them. -/
theorem apart_of_bytes {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n2, ¬InRange b n (b2 + BitVec.ofNat 64 i)) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact h j hj (by rw [← hj']; exact inRange_of_lt _ hi)

variable [Kraken.Labels] {c : Call}

theorem entry_regions (c : Call) :
    entry.regions (gE c) = [(c.base, frameSize + 8), (c.out, outBytes), (gotAddr "malloc", 8),
      (gotAddr "memset", 8), (gotAddr "memcpy", 8)] := rfl

theorem Entry.frame_got (he : Entry c) {l : Label} (hl : l ∈ runtimeSyms) :
    Apart c.base (frameSize + 8) (gotAddr l) 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  have hnw := he.frame_clean.1
  unfold NoWrap at hnw
  refine apart_of_bytes (by omega) (by decide) fun i hi h => he.gotOff l hl i hi ?_
  unfold scratchRet
  rw [inRange_iff hnw, h4] at h
  rw [inRange_iff (by rw [h3]; omega), h3]
  omega

theorem Entry.out_got (he : Entry c) {l : Label} (hl : l ∈ runtimeSyms) :
    Apart c.out outBytes (gotAddr l) 8 :=
  apart_of_bytes (by decide) (by decide) fun i hi h => he.outGot l hl i hi h

omit [Kraken.Labels] in
theorem gotSyms_sub {l : Label} (hl : l ∈ gotSyms) : l ∈ runtimeSyms := by
  simp only [gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> simp [runtimeSyms]

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : Entry c) :
    At2 k c.m0 frameSize (Out c) NoH entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ (rtRel c.σ.own) := by
  have hm : gotSyms.all (· ∈ runtimeSyms) = true := by decide
  have hmal : "malloc" ∈ runtimeSyms := by decide
  have hset : "memset" ∈ runtimeSyms := by decide
  have hcpy : "memcpy" ∈ runtimeSyms := by decide
  have hclean : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.regions (gE c))[r]? = some (b, n) → Clean c b n := by
    intro r b n hr
    rw [entry_regions] at hr
    match r, hr with
    | 0, hr => cases hr; exact he.frame_clean
    | 1, hr => cases hr; exact he.out_clean
    | 2, hr => cases hr; exact he.got_clean hmal
    | 3, hr => cases hr; exact he.got_clean hset
    | 4, hr => cases hr; exact he.got_clean hcpy
  refine At2.toRel <| At2.entry2 (k := k) (m0 := c.m0) (fsz := frameSize) (rest := [(Reg64.rdi.idx, 56)]) (labs := gotLabs gotSyms)
    (lw := gotWords 1 gotSyms) (ret := 38) (ro := gotRo 1 3) ⟨fun r b n hr => (hclean r b n (by exact hr)).1,
      fun r b n hr => (hclean r b n (by exact hr)).2.1, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    (entryGot_words (rest := [(Reg64.rdi.idx, 56)]) (syms := gotSyms) (ret := 38)
      fun l hl i hi => bytes_of_wordAt (he.got.1 l (gotSyms_sub hl)).1 i hi)
    (fun r b n hr i hi => (hclean r b n (by exact hr)).2.2 i hi)
    ⟨⟨⟨he.inv, he.liveApart, he.got⟩, fun p hp => Or.inl hp, ⟨rfl, rfl⟩, rfl, fun b hb => nomatch hb⟩, he.df⟩
  change (entry.regions (gE c))[r]? = _ at hr
  change (entry.regions (gE c))[r']? = _ at hr'
  rw [entry_regions] at hr hr'
  have hro' : r ∉ ([2, 3, 4] : List Nat) := by exact hro
  have fo := he.apart_frame he.outOff
  have fg1 := he.frame_got hmal
  have fg2 := he.frame_got hset
  have fg3 := he.frame_got hcpy
  have og1 := he.out_got hmal
  have og2 := he.out_got hset
  have og3 := he.out_got hcpy
  unfold Apart at fo fg1 fg2 fg3 og1 og2 og3
  match r, r', hr, hr' with
  | 0, 1, hr, hr' => cases hr; cases hr'; omega
  | 0, 2, hr, hr' => cases hr; cases hr'; omega
  | 0, 3, hr, hr' => cases hr; cases hr'; omega
  | 0, 4, hr, hr' => cases hr; cases hr'; omega
  | 1, 0, hr, hr' => cases hr; cases hr'; omega
  | 1, 2, hr, hr' => cases hr; cases hr'; omega
  | 1, 3, hr, hr' => cases hr; cases hr'; omega
  | 1, 4, hr, hr' => cases hr; cases hr'; omega
  | 0, 0, _, _ => exact absurd rfl hne
  | 1, 1, _, _ => exact absurd rfl hne
  | 2, _, _, _ => exact absurd (by decide) hro'
  | 3, _, _, _ => exact absurd (by decide) hro'
  | 4, _, _, _ => exact absurd (by decide) hro'

end

end ProverX64V3Clmul.BitFold
