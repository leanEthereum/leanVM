module

public import ProverAsm.Layout.X64.Build.Kit

/-!
# The build fragment's start: `BuildPre` is at the cut `c0`

At the fragment's start `m` (`proveBuildLoc`, directive 118), the machine is at `c0` (`start_at`), as a function
entered from `m` with `fsz = 8`, the ghosts `startG m` (`Build.Kit`). The regions (`buildRegions`) are what
`BuildPre` states of them: the frame (`FragmentFrame`, its return slot from the stack), the execution's 296 bytes
and the steps' `Blocks` (`buildReads`: mapped by `ExecAt`'s and `BlocksAt`'s words, off the stack and apart from the
frame), `malloc`'s GOT slot (`GotSlots`, `GotApart`). The outer memory `Out` is a parameter, apart from them.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Keep (word_frameAt inRange_add byteOf_digit)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat}
  {pool wp cell tb tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}

/-- **A region of `buildReads` is apart from the frame** with its return slot: apart from the frame's bytes
(`BuildPre.apartFrame`) and off the stack, which holds the return slot. -/
theorem read_apart (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) (hS : 8 ≤ S)
    {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m) :
    Apart (rspOf m - BitVec.ofNat 64 8) 2896 r.1 r.2 := by
  obtain ⟨hoff, -, -, hap⟩ := h.read hr
  have hn : 0 < r.2 := by
    simp only [buildReads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  have hF := h.frame
  have hstk := h.rtPre.1
  have h8 := hF.1
  have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hfb := Fragment.fragBase_toNat (m := m) h8
  have hsub := Fragment.sub_toNat hstk.1
  refine Fragment.apart_of_disjoint (by decide) hn (by unfold NoWrap; rw [hfb]; omega) hoff.1 fun p h1 h2 => ?_
  rw [inRange_iff (by rw [hfb]; omega), hfb] at h1
  by_cases hp : (rspOf m).toNat ≤ p.toNat
  · have hin : InRange (rspOf m) 2888 p := (inRange_iff hnw).mpr ⟨hp, by omega⟩
    exact hap p ⟨_, List.mem_singleton_self _, hin⟩ ⟨r, List.mem_singleton_self _, h2⟩
  · have hap2 := hoff.2
    rw [inRange_iff hoff.1] at h2
    unfold Apart at hap2
    rw [hsub] at hap2
    omega

end

/-! ## The start -/

section
variable [Host]

theorem c0_env_regions (m d : MachineData) (k : Nat) :
    (c0.envAt k (startG m) d).regions = buildRegions m := rfl

/-- **The fragment's start is at `c0`**: from `BuildPre` (with at least 8 bytes of stack, the return slot below
RSP), at directive 118 of code placed at `k`, as a function entered from `m` with `fsz = 8`, the ghosts `startG m`,
an outer memory `Out` apart from the cut's regions, any heap part `H` and facts `P` that hold at the start. -/
theorem start_at {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb tlsIndex dtpoff : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {m : MachineData} {k : Nat}
    (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) (hS : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hOut : ∀ p, Out p → ¬ InRegions (buildRegions m) p) (hP : P (startG m) m) :
    At2 k m 8 Out H c0 P (startG m) ⟨m, Host.addrOf (k + c0.i)⟩ := by
  have hF := h.frame
  have hRt := h.rtPre
  have hstk := hRt.1
  have hfm : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 2896 := hF.mapped hstk hS
  have hmap : Mapped m.dmem (rspOf m) 2888 := hF.2.2.1
  have h8 := hF.1
  have hnwF : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hnw0 : NoWrap (rspOf m - BitVec.ofNat 64 8) 2896 := hF.noWrap
  have hfb := Fragment.fragBase_toNat (m := m) h8
  have hmal : ("malloc" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hgw, hgnw, -⟩ := hRt.2.2.2.2.1.1 _ hmal
  -- `malloc`'s GOT slot is apart from the frame (`GotApart`)
  have hapG : Apart (rspOf m - BitVec.ofNat 64 8) 2896 (gotAddr "malloc") 8 :=
    Fragment.apart_of_disjoint (by decide) (by decide) hnw0 hgnw fun p h1 h2 => by
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hgnw h2
      exact hF.gotApart _ hmal i hi h1
  -- the regions: the frame, the execution and the `Blocks`, the GOT slot
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (buildRegions m)[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m - BitVec.ofNat 64 8 ∧ n = 2896) ∨ (r = 3 ∧ b = gotAddr "malloc" ∧ n = 8) ∨
        (0 < r ∧ r < 3 ∧ (b, n) ∈ buildReads proveBuildLoc m) := by
    intro r b n hr
    match r, hr with
    | 0, hr => cases hr; exact .inl ⟨rfl, rfl, rfl⟩
    | 1, hr => cases hr; exact .inr (.inr ⟨by omega, by omega, List.mem_cons_self⟩)
    | 2, hr => cases hr; exact .inr (.inr ⟨by omega, by omega, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    | 3, hr => cases hr; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | _ + 4, hr => cases hr
  have hwf : (c0.envAt k (startG m) m).WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    · rw [c0_env_regions] at hr
      rcases hreg r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, hm⟩
      · exact hnw0
      · exact hgnw
      · exact (h.read hm).1.1
    · rw [c0_env_regions] at hr
      rcases hreg r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, hm⟩
      · exact hfm i hi
      · exact hgw.1 i hi
      · exact h.read_mapped hm i hi
    · rw [c0_env_regions] at hr hr'
      have hro : r ∉ [1, 2, 3] := hro
      rcases hreg r b n hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨h1, h2, -⟩
      · rcases hreg r' b' n' hr' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, hm⟩
        · exact absurd rfl hne
        · exact hapG
        · exact read_apart h hS hm
      · exact absurd (by simp) hro
      · exact absurd (by simp; omega) hro
  have hb : ∀ r b n, (c0.envAt k (startG m) m).regions[r]? = some (b, n) →
      (c0.envAt k (startG m) m).base r = b := fun r b n hr => by
    show (((c0.envAt k (startG m) m).regions[r]?).map (·.1)).getD 0 = b
    rw [hr]; rfl
  have h0 : (c0.envAt k (startG m) m).regions[0]? = some (rspOf m - BitVec.ofNat 64 8, 2896) := rfl
  have hb0 : (c0.envAt k (startG m) m).base 0 = rspOf m - BitVec.ofNat 64 8 := hb 0 _ 2896 h0
  have hb1 : (c0.envAt k (startG m) m).base 1 = proveBuildLoc.exec m := hb 1 _ 296 rfl
  have hb2 : (c0.envAt k (startG m) m).base 2 = reg m .rbx := hb 2 _ 24 rfl
  -- a frame word's bytes
  have hin : ∀ o, o + 8 ≤ 2888 → ∀ i < 8, m.dmem.get? ((c0.envAt k (startG m) m).base 0 +
      BitVec.ofNat 64 (o + 8 + i)) = some (NativeRustcX64.Sym.byteOf (word m.dmem (frameAt m o)) i) := fun o ho i hi => by
    rw [hb0, Fragment.fragBase_add m (by omega), show o + 8 + i - 8 = o + i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    exact get?_of_word (hmap.shift (o := o) (n' := 8) ho) hi
  have hfix : Fixed m 8 (startG m) :=
    ⟨fun r => by
      show (if r.idx < 18 then fixedG m 8 r.idx else _) = _
      simp only [show r.idx < 18 by cases r <;> decide, ↓reduceIte]
      exact fixedG_reg m 8 r, rfl, BitVec.sub_add_cancel _ _⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => ?_)
    (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq)
    (frameAligned_ok h8 hnwF h.2.1 h0),
    Kept.refl _, SameOutside.refl _ _, fun r b n hr _ i hi hO => ?_, fun r hr => by simp [c0] at hr, hP⟩
  · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf m = (c0.envAt k (startG m) m).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg m .rbx = (c0.envAt k (startG m) m).base 2 + BitVec.ofInt 64 0
      rw [hb2]
      exact (BitVec.add_zero _).symm
    all_goals exact (hfix.regs _).symm
  · simp only [c0, inW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · show m.dmem.get? (gotAddr "malloc" + BitVec.ofNat 64 (0 + i)) =
        some (NativeRustcX64.Sym.byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [Nat.zero_add, hgw.byte hi, byteOf_digit]
    · show m.dmem.get? ((c0.envAt k (startG m) m).base 0 + BitVec.ofNat 64 (192 + 8 + i)) =
        some (NativeRustcX64.Sym.byteOf ((c0.envAt k (startG m) m).base 1 + BitVec.ofInt 64 0) i)
      have hex : proveBuildLoc.exec m = word m.dmem (frameAt m 192) := by
        show BitVec.ofNat 64 (frameWord m 192) = _
        rw [← word_frameAt hmap (o := 192) (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hex]
      exact hin 192 (by omega) i hi
    · exact hin 112 (by omega) i hi
  · simp only [c0, labs1, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rfl
  · rw [c0_regions] at hr
    have hn : n ≤ 2896 := by
      rcases hreg r b n hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, hm⟩
      · omega
      · omega
      · simp only [buildReads, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        omega
    exact hOut _ hO ⟨(b, n), List.mem_of_getElem? hr, inRange_add b hi (by omega)⟩

end

end

end ProverAsm.Layout.X64.Build
