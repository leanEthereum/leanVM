module

public import ProverAsm.Commit.X64.Absorb.AC
public import ProverAsm.Commit.X64.Absorb.Exit

/-!
# `MerkleBuilder::absorb`: the return

From `cC` (`absorb_exit`): the epilogue pops the frame and returns, in `AbsorbPost`. The model's `absorb` of
the block keeps every written node and the `Stage` of the blocks with the block done (`absorb_safe`), so the flags are `FlagsAt`
with it set; memory changed only in the frame, the builder's `OnceLock`, the bytes the model's `absorb`
writes and the block's flag (`exit_cases`, `PC`'s frame).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open LeanVM.Parameters LeanVM.Semantics

set_option Elab.async false

@[expose] public section

/-- The builder's buffers with flags: its nodes and counters, then the flags. -/
theorem builderRegions_tail (p np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat))
    (st : Builder) :
    (builderRegions p np up ups fp st).tail = (builderRegions p np up ups none st).tail ++ fp.toList := by
  simp [builderRegions]

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **A byte the run may have changed**, by the frame of a cut from the claim on: the runtime's, the stack's,
the builder's `OnceLock`, one of the builder's buffers, or not data memory at the entry. -/
theorem exit_cases (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c P g s) (hrs : c.rs = rs3) (hd : c.dirty = dirtyO)
    (hb1 : (c.envAt k g s.data).regions[1]? = some (reg m0 .rdi, 328)) {q : BitVec 64}
    (hq : InLim (c.envAt k g s.data) (c.dirty ++ limF) q ∨ False ∨ OutF σ0 S fsz m0 (Xa m0 st np up ups fp) q ∨
      Unm m0 q) :
    σ0.own q ∨ scratch m0 S q ∨ InRange (off (reg m0 .rdi) 288) 24 q ∨ Xa m0 st np up ups fp q ∨
      (m0.dmem.get? q).isNone := by
  have hrt := apre_rt h
  have hr0 : c.rs[0]? = some (17, fsz + 8) := by rw [hrs]; rfl
  have hscr : ∀ {l : List (Nat × Nat × Nat)}, l = limF → InLim (c.envAt k g s.data) l q → scratch m0 S q :=
    fun hl hi => inLim_scratch hrt hS hA hr0 (l := limF) (by decide) (hl ▸ hi)
  rcases hq with hq | hq | hq | hq
  · rw [hd, show dirtyO ++ limF = limF ++ [(1, 288, 312)] ++ limF from rfl, inLim_append, inLim_append] at hq
    rcases hq with (hq | hq) | hq
    · exact .inr (.inl (hscr rfl hq))
    · -- the `OnceLock`, in region 1
      right; right; left
      obtain ⟨r, hr, b, sz, hb, h1, h2⟩ := hq
      simp only [List.mem_singleton] at hr
      subst hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hb1))
      exact once_of_lt (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
        ⟨h1, h2⟩
    · exact .inr (.inl (hscr rfl hq))
  · exact hq.elim
  · rcases hq with hq | hq | hq
    · exact .inl hq
    · right; left
      have : (q - (rspOf m0 - BitVec.ofNat 64 S)).toNat < S - fsz := hq
      show (q - (rspOf m0 - BitVec.ofNat 64 S)).toNat < S
      omega
    · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inr (.inr hq)))

/-- **`absorb`'s return, without the model** (`absorb_exit_w`), from its entry `m0` and its epilogue `s0`: at the
return address, RSP `8` above, the callee-saved registers kept and the direction flag clear; memory as at `s0`
but the stack, and as at `m0` but the runtime's memory, the stack, the builder's `OnceLock` but its padding (its
first `20` bytes), its buffers and what was not data memory; the flags `fl` at `s0`'s `OnceLock`, the entry's or
fresh ones, and the runtime in `absorb`'s `RtPost`, given nothing, its live blocks kept, its one new live block the
fresh flags'; the hole left alone since `m0` (`HoleKept`). What a concurrent call's return uses: no `FlagsAt`,
`Stage` or builder (`absorb_exit` adds them for a sequential call). -/
def AbsorbRetW (rt : Runtime) (S : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (m0 : MachineData) (s0 s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ s.data.df = false ∧
    SameOutside s0.data.dmem s.data.dmem (scratchRet m0 S) ∧ Kept s0.data.dmem s.data.dmem ∧
    SameOutside m0.dmem s.data.dmem (fun q => σ0.own q ∨ scratch m0 S q ∨ InRange (off (reg m0 .rdi) 288) 20 q ∨
      Xa m0 st np up ups fp q ∨ (m0.dmem.get? q).isNone) ∧
    ∃ σ fl, OnceLockAt s0.data.dmem (off (reg m0 .rdi) 288) (some fl) ∧
      RtPost rt S σ0 σ (InRegions (builderRegions (reg m0 .rdi) np up ups fp st)) m0 s.data ∧ NoGift σ0 σ m0 ∧
      (KeepsLive σ0 σ ∧ ∀ b ∈ σ.live, b ∈ σ0.live ∨ (fp = none ∧ b = fl)) ∧
      (fp = none → Fresh S σ0 σ m0 s.data fl.1 fl.2) ∧ (∀ f, fp = some f → fl = f) ∧ HoleKept m0 s.data

/-- **The return, without the model**: from `cC`, the epilogue returns (`AbsorbRetW`); under any step relation that takes the steps within `absorb`'s accesses. -/
theorem absorb_exit_wR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
      (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g s0) :
    Eventually tr (AbsorbRetW rt S σ0 st np up ups fp m0 s0) s0 := by
  have hrt := apre_rt h
  obtain ⟨-, -, hdf, -, -, hon, -, -⟩ := hA.p
  obtain ⟨σ, ⟨f, nf⟩, hσ0, hkl, hol0, -, -, hnone, hsome, hhk⟩ := id hon
  have hin := cut_in h hS hA rfl rfl rfl
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) wC ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpc', hrsp', hsv, hfr⟩ := hA.exit hm hpc (lim := limF) eR_ok
  have hso : SameOutside s0.data.dmem s.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eR_ww
  have hk1 : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
  have hb1 : (cC.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by
    rw [rs3_regions (k := k) hA rfl rfl (d := s0.data)]; rfl
  have hσ : RtIn rt σ0 m0 (fun _ => False) σ s.data :=
    hσ0.frame hso hk1 (fun a ha ho => hσ0.not_stack hrt (fun _ h => h.elim) ha ho)
      fun l hl i hi hs => hrt.2.2.2.2.2 l hl i hi hs
  refine ⟨hpc', hrsp', (df_leaf hm).trans hdf, hso, hk1, fun q hq => ?_,
    σ, (f, nf), hol0, ⟨hsv, hσ.1, hσ.2.1, hfr.mono fun q hq => ?_, fun q ho => ?_, hσ.2.2.1⟩,
    fun q ho => ?_, ⟨hkl.1, hkl.2.1⟩, fun h0 => ?_, hsome, hhk.trans (holeKept_of_match hm hA.wf rfl)⟩
  · -- the frame, the `OnceLock`'s padding as at the entry
    by_cases hpad : ∃ i, 308 ≤ i ∧ i < 312 ∧ q = reg m0 .rdi + BitVec.ofNat 64 i
    · obtain ⟨i, hi1, hi2, rfl⟩ := hpad
      rw [hso _ (p_mine h (show i < 328 by omega)).2.2.1, hkl.2.2 i hi1 hi2]
    · refine hfr q fun hq' => hq ?_
      rcases exit_cases h hS hA rfl rfl hb1 hq' with h' | h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · obtain ⟨i, hi, rfl⟩ := InRange.exists h'
        by_cases h20 : i < 20
        · exact .inr (.inr (.inl (Runtime.inRange_add h20)))
        · exact absurd ⟨288 + i, by omega, by omega, by simp only [off]; rw [addr_add]⟩ hpad
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inr (.inr (.inr (.inr h')))
  · -- `RtPost`'s frame
    rcases exit_cases h hS hA rfl rfl hb1 hq with hq | hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · refine .inr (.inr (.inl ⟨(reg m0 .rdi, builderBytes), by simp [builderRegions], ?_⟩))
      have hnw := (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
      exact InRange.of_off hnw (show 288 + 24 ≤ 328 by omega) hq
    · obtain ⟨r, hr, hin⟩ := hq
      exact .inr (.inr (.inl ⟨r, List.mem_of_mem_tail hr, hin⟩))
    · exact .inr (.inr (.inr hq))
  · rcases hσ.2.2.2 q ho with h0 | h0 | h0
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact h0.elim
  · -- nothing given to the runtime
    rcases hσ.2.2.2 q ho with h0 | h0 | h0
    · exact .inl h0
    · exact .inr h0
    · exact h0.elim
  · obtain ⟨-, hfr0⟩ := hnone h0
    exact ⟨⟨fun j hj => hk1 _ (hfr0.1.1 j hj), hfr0.1.2.1, hfr0.1.2.2⟩, hfr0.2⟩

/-- **The return, without the model** (`absorb_exit_wR`). -/
theorem absorb_exit_w (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
      (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g s0) :
    Eventually (step1 Host.exe) (AbsorbRetW rt S σ0 st np up ups fp m0 s0) s0 :=
  absorb_exit_wR lift_step1 hp h hS hA

/-- **The return**: from `cC`, the epilogue returns in `absorb`'s contract: `absorb_exit_w`, with the builder
of the model's `absorb` and, from the entry's flags (`hF`), the flags with the block's set. -/
theorem absorb_exit (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hF : FlagsAt m0.dmem st fp done)
    (hS : fsz ≤ S) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
      (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g s0) :
    Eventually (step1 Host.exe) (fun s => s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧
      AbsorbPost rt S lanes σ0 st np up ups fp done first xs m0 s.data) s0 := by
  obtain ⟨hd, h24f, -, hsh, hbl, hon, hkx, hB⟩ := hA.p
  obtain ⟨hpow, -, -, -, h24⟩ := id hbl
  obtain ⟨hlanes, ⟨K, hK, hK62⟩, -⟩ := apre_b h
  have hcutc := cut_le_block hsh hbl
  generalize hc : (g 25).toNat = c at hpow hd hon h24 hcutc
  obtain ⟨hcK, hfirst, hgK⟩ := block_facts hbl hK hc
  have hlen : (rowsOf st.leaves.rowBytes xs).length = 2 ^ c := (rows_length hsh).trans hpow
  have hblk : first / (rowsOf st.leaves.rowBytes xs).length = first >>> c := by
    rw [hlen, Nat.shiftRight_eq_div_pow]
  obtain ⟨_, ⟨f, nf⟩, _, _, hol0, _, hfl0, hnone, hsome, -⟩ := id hon
  have hnf : nf = st.numLeaves >>> c := by
    rw [← h24]
    rcases hfp : fp with _ | f0
    · exact (hnone hfp).1
    · have := h24f f0 hfp
      rw [← hsome f0 hfp] at this
      exact this
  have hblkN : first >>> c < nf := by
    rw [hnf, hK, Nat.shiftRight_eq_div_pow (2 ^ K), Nat.pow_div hcK (by decide)]; exact hgK
  obtain ⟨hf1, hf2, hf3, -⟩ := Builder.absorb_fields (π := keccakF1600) st first (rowsOf st.leaves.rowBytes xs)
  -- the model's `Stage` with the block done
  have hsafe : Builder.Grows st (absorbSt st first xs) ∧ Builder.Stage st.numLeaves st.lanes 64 st.cut
      (2 ^ (c - st.cut)) (fun x => done x || x == first >>> c) (absorbSt st first xs) := by
    have hS := stage_of_flags hF hK hK62 hcK hcutc (hlanes ▸ hl0) (hlanes ▸ hl)
      fun f hf => by rw [h24f f hf, h24]
    have := Builder.absorb_safe (π := keccakF1600) hK (hlanes ▸ hl0) (hlanes ▸ hl) rfl rfl rfl hcutc
      hF.1 hcK hlen hS hd hgK
    rwa [← hfirst] at this
  obtain ⟨hgrow, hS'⟩ := hsafe
  refine (absorb_exit_w hp h hS hA).mono fun s ⟨hpc', hrsp', hdf', hso, hk1, hfr, σ, fl, hol, hpost, hng, hkl,
    hfresh, hsome', hhk⟩ => ?_
  obtain rfl : fl = (f, nf) := onceLockAt_some_unique hol hol0
  refine ⟨hpc', hrsp', σ, (f, nf), hpost, hng, hkl.1, hdf', ?_,
    ⟨by rw [hf3]; exact hF.1, c, ?_, by rw [hf3]; exact hcutc, fun i hi => ?_, fun i hi => ?_, ?_⟩,
    fun q hq => ?_, hfresh, hsome', show nf = _ by rw [hnf, hlen, Nat.shiftRight_eq_div_pow], hgrow, hhk⟩
  · -- the builder
    exact builderAt_of_same h hf1 hf3 (hB _ hol0) hol0 hso hk1
  · -- the flags' count
    rw [hf1, hnf, hK, Nat.shiftRight_eq_div_pow, Nat.pow_div hcK (by decide), ← Nat.pow_add, Nat.sub_add_cancel hcK]
  · -- a flag
    obtain ⟨-, -, hns, hv⟩ := hfl0 i hi
    rw [hso _ hns, hv, hblk]
  · -- no flag past the count
    have hdn : done i = false := by
      obtain ⟨-, hF⟩ := hF
      rcases hfp : fp with _ | ⟨f0, n0⟩
      · rw [hfp] at hF; exact hF.1 i
      · rw [hfp] at hF
        obtain ⟨-, -, -, -, hbeyond, -⟩ := hF
        obtain ⟨-, rfl⟩ := Prod.mk.inj (hsome _ hfp)
        exact hbeyond i hi
    beta_reduce
    rw [hdn, hblk]
    simp only [Bool.false_or, beq_eq_false_iff_ne]
    omega
  · -- the `Stage`
    rw [hf1, hf2, hf3, hblk]
    exact hS'
  · -- `absorb`'s frame
    by_cases hX : Xa m0 st np up ups fp q
    · obtain ⟨r, hr, hin⟩ := hX
      rw [builderRegions_tail] at hr
      rcases List.mem_append.mp hr with hr | hr
      · -- the nodes and the counters
        have hxn : Xn m0 st np up ups q := ⟨r, hr, hin⟩
        have hsm : (m0.dmem.get? q).isSome :=
          Option.isSome_iff_ne_none.mpr fun h0 => hq (.inr (.inr (.inl (by rw [h0]; rfl))))
        exact (hso q (xa_off h (xn_xa hxn))).trans (hkx q hxn hsm fun hw => hq (.inr (.inr (.inr (.inl hw)))))
      · -- a flag of the entry's, not the block's
        rcases hfp : fp with _ | f0
        · rw [hfp] at hr; cases hr
        · rw [hfp] at hr
          obtain rfl := List.mem_singleton.mp hr
          obtain rfl := hsome _ hfp
          have he : q = off f (q - f).toNat := by
            simp only [off, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            rw [BitVec.add_comm, BitVec.sub_add_cancel]
          have hi : (q - f).toNat < nf := hin
          obtain ⟨-, -, hns, hv⟩ := hfl0 _ hi
          obtain ⟨-, hF⟩ := hF
          rw [hfp] at hF
          obtain ⟨-, -, -, hvals, -⟩ := hF
          rw [he, hso _ hns, hv, hvals _ hi]
          by_cases hib : (q - f).toNat = first >>> c
          · exact (hq (.inr (.inr (.inr (.inr (.inr ⟨f, nf, hfp, by rw [hblk, ← hib]; exact he⟩)))))).elim
          · have hfalse : ((q - f).toNat == first >>> c) = false := by simpa using hib
            simp only [hfalse, Bool.or_false]
    · refine hfr q fun h1 => ?_
      rcases h1 with h1 | h1 | h1 | h1 | h1
      · exact hq (.inl h1)
      · exact hq (.inr (.inl h1))
      · exact hq (.inr (.inr (.inr (.inr (.inl (Nat.lt_of_lt_of_le h1 (by decide)))))))
      · exact hX h1
      · exact hq (.inr (.inr (.inl h1)))

end

end

end ProverAsm.Commit.X64.Absorb
