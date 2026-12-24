module

public import ProverAsm.Commit.X64.Absorb.Acc
public import ProverAsm.Commit.X64.Absorb.Entry

/-!
# `MerkleBuilder::absorb`: from the entry to `c4`

The entry cut (`Cut2.entryGot`: the frame, the builder, `memcpy`'s GOT slot) from `AbsorbPre`
(`aentry_at`), and the walk to `c4` (`aentry_step`): the rows' bytes `8 · len` divided by the row's, by a
64-bit or, both below `2^32`, a 32-bit `div`. Before the walk the entry's ghosts `40` and `41` are set to
the quotient and the remainder (`At2.update`), which `step_div` then gives RAX and RDX.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (load_usize df_leaf)

open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- At `c4`: the rows' count `n` (ghost 20), their bytes (21), the row's (22); the outer memory's part
`X` (the builder's buffers) as at the entry; the hole left alone since the entry (`HoleKept`). -/
def P4 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (X : BitVec 64 → Prop) (st : Builder)
    (xs : List K) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtIn rt σ0 m0 X σ0 d ∧ (g 22).toNat = st.leaves.rowBytes ∧
    (g 21).toNat = 8 * xs.length ∧ (g 20).toNat = 8 * xs.length / st.leaves.rowBytes ∧
    (∀ a, X a → d.dmem.get? a = m0.dmem.get? a) ∧ HoleKept m0 d

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {a : BitVec 64} (h : scratch m S a) :
    scratchRet m S a := by
  unfold scratch at h; unfold scratchRet InRange at *; omega

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev ag0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 fsz (gotLabs ["memcpy"])

theorem ag0_17 : ag0 m0 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [ag0, entryG_low (by decide)]; rfl

theorem ag0_reg (r : Reg64) : ag0 m0 r.idx = m0.regs.get64 r := by
  rw [ag0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 fsz r

theorem ag0_18 : ag0 m0 18 = gotAddr "memcpy" := by
  unfold ag0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

/-- The entry's regions, under ghosts that agree with the entry's on the bases. -/
theorem aentry_regions {g : Nat → BitVec 64} (h17 : g 17 = ag0 m0 17) (h5 : g 5 = ag0 m0 5)
    (h18 : g 18 = ag0 m0 18) {d : MachineData} :
    (entry.envAt k g d).regions =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)] := by
  show [(g 17, fsz + 8), (g 5, 328), (g 18, 8)] = _
  rw [h17, h5, h18, ag0_17, ag0_18, show (5 : Nat) = Reg64.rdi.idx from rfl, ag0_reg]

/-- The entry's regions: the frame, the builder, `memcpy`'s slot. -/
theorem aregs_ok (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {b : BitVec 64} {n : Nat}
    (hb : (b, n) ∈ [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)]) :
    RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr fun i hi => p_mine h hi
  · exact .inr fun i hi => got_mine h (by decide) hi

/-- **The entry's environment is well formed.** -/
theorem aentry_wf (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) :
    (entry.envAt k (ag0 m0) m0).WFRo := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hreg := aentry_regions (k := k) (m0 := m0) (g := ag0 m0) rfl rfl rfl (d := m0)
  obtain ⟨⟨hnwp, happ⟩, -⟩ := aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [builderRegions])
  obtain ⟨hgot, -⟩ := apre_got h
  obtain ⟨-, hnwg, hapg, hareas⟩ := hgot.1 "memcpy" (by simp [absorbGot])
  have hgp := hareas (reg m0 .rdi, builderBytes) (by simp [builderRegions])
  unfold NoWrap at hnwp hnwg
  unfold Apart at happ hapg hgp
  rw [hlo] at happ hapg
  simp only [builderBytes] at happ hgp hnwp
  refine wfro_of (fun x hx => ?_) (fun x hx i hi => ?_) ?_
  · rw [hreg] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · unfold NoWrap; rw [hf]; omega
    · exact hnwp
    · exact hnwg
  · obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hx
    rw [hreg] at hr
    exact ((aregs_ok h (List.mem_of_getElem? hr)).facts hrt hS (fun a => xa_off h) hi).1
  · rw [hreg]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Apart, List.Pairwise.nil, and_true]
    rw [hf]
    refine ⟨⟨?_, ?_⟩, ?_, fun _ h => h.elim⟩
    all_goals simp only [fsz] at hS ⊢; omega

/-- **At the entry.** -/
theorem aentry_at (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) :
    AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) entry (fun _ d => d.df = false) (ag0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hgot, -⟩ := apre_got h
  have hg : GotAt m0 S (aRsP m0 st np up ups fp xs) ["memcpy"] := hgot.symbols (by decide)
  exact At2.entry2 (aentry_wf h hS)
    (entryGot_words (rest := [(5, 328)]) (syms := ["memcpy"]) (ret := 0)
      (fun _ hl _ hi => hg.byte hl hi))
    (fun r b sz hr i hi => by
      have hr' : (entry.envAt k (ag0 m0) m0).regions[r]? = some (b, sz) := hr
      rw [aentry_regions rfl rfl rfl] at hr'
      exact ((aregs_ok h (List.mem_of_getElem? hr')).facts (apre_rt h) hS (fun a => xa_off h) hi).2)
    (apre_df h)

/-- The ghosts of the entry with the quotient and the remainder of `a` by `b`. -/
abbrev ag1 (m0 : MachineData) (a b : Nat) : Nat → BitVec 64 :=
  setG (setG (ag0 m0) 40 (BitVec.ofNat 64 (a / b))) 41 (BitVec.ofNat 64 (a % b))

theorem ag1_low {a b j : Nat} (hj : j < 18) : ag1 m0 a b j = ag0 m0 j := by
  unfold ag1
  rw [setG_ne (by omega), setG_ne (by omega)]

/-- **The builder's buffers across a leaf** that writes only the frame below its return address. -/
theorem xa_leaf (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s s' : MachineState} {Sy : SState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c P g s) (hrs : c.rs[0]? = some (17, fsz + 8))
    (hm : Match (c.envAt k g s.data) Sy s'.data) (hw : writesWithin Sy limF = true)
    (hx : ∀ a, Xa m0 st np up ups fp a → s.data.dmem.get? a = m0.dmem.get? a) :
    ∀ a, Xa m0 st np up ups fp a → s'.data.dmem.get? a = m0.dmem.get? a := fun a ha =>
  (hm.sameOutside_within hA.wf hw a fun hl => xa_off h ha (scratchRet_of_scratch
    (inLim_scratch (apre_rt h) hS hA hrs (l := limF) (by decide) hl))).trans (hx a ha)

/-- **From the entry to `c4`**, under any step relation that takes the steps within `absorb`'s accesses. The
zero row's panic (`wEP`) is unreachable: the row's bytes are positive (`LeafOk`). -/
theorem aentry_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) :
    Eventually tr (fun s =>
      ∃ g, AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c4 (P4 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g s)
      ⟨m0, Host.addrOf k⟩ := by
  have hrt := apre_rt h
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
  -- the rows' bytes `a` and the row's `b`
  have hL := apre_lenB h
  have hb0 : 0 < st.leaves.rowBytes := (apre_leaf h).1
  have hbU : UsizeAt m0.dmem (off (reg m0 .rdi) 8) st.leaves.rowBytes := (apre_b h).2.2.2.1.1
  have hb64 : st.leaves.rowBytes < 2 ^ 64 := hbU.1
  have ha64 : 8 * xs.length < 2 ^ 64 := by omega
  -- the entry, its ghosts 40 and 41 the quotient and the remainder
  have hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) entry (fun _ d => d.df = false)
      (ag1 m0 (8 * xs.length) st.leaves.rowBytes) ⟨m0, Host.addrOf k⟩ :=
    At2.update (At2.update (aentry_at (k := k) h hS) (by decide) (by decide) entry_free40
      (fun _ => Iff.rfl) (apre_df h)) (by decide) (by decide) entry_free41 (fun _ => Iff.rfl) (apre_df h)
  have hreg := aentry_regions (k := k) (m0 := m0) (g := ag1 m0 (8 * xs.length) st.leaves.rowBytes)
    (ag1_low (by decide)) (ag1_low (by decide)) (setG_ne (by decide) |>.trans (setG_ne (by decide)))
    (d := m0)
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  have hb1 : (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0).regions[1]? =
      some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  -- the loads and the ghosts the walk reads
  have l8 : (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0).load 1 8 8 =
      BitVec.ofNat 64 st.leaves.rowBytes :=
    load_mine hrt hS hA (by decide) hb1 hbU (p_mine8 h (by decide))
  have v2 : ag1 m0 (8 * xs.length) st.leaves.rowBytes 2 = BitVec.ofNat 64 xs.length := by
    rw [ag1_low (by decide), show (2 : Nat) = Reg64.rcx.idx from rfl, ag0_reg]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change xs.length < 2 ^ 64; omega)]
    exact apre_len h
  have v40 : ag1 m0 (8 * xs.length) st.leaves.rowBytes 40 =
      BitVec.ofNat 64 (8 * xs.length / st.leaves.rowBytes) := by
    unfold ag1
    rw [setG_ne (by decide), setG_eq]
  have v41 : ag1 m0 (8 * xs.length) st.leaves.rowBytes 41 =
      BitVec.ofNat 64 (8 * xs.length % st.leaves.rowBytes) := setG_eq
  have e8 : BinOp.apply .shl .W64 (ag1 m0 (8 * xs.length) st.leaves.rowBytes 2) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (8 * xs.length) := by
    rw [v2]; exact shl3_apply (by omega)
  have hq := div64_apply _ _ ha64 hb64
  -- the edge's facts at `c4`, for either path
  have hP4 : ∀ {σ : List (Nat × Sym)} {Sy : SState} {s : MachineState},
      Match (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0) Sy s.data →
      writesWithin Sy limF = true →
      (gOf σ (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0) 22).toNat =
        st.leaves.rowBytes →
      (gOf σ (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0) 21).toNat = 8 * xs.length →
      (gOf σ (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0) 20).toNat =
        8 * xs.length / st.leaves.rowBytes →
      P4 rt σ0 m0 (Xa m0 st np up ups fp) st xs
        (gOf σ (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0)) s.data :=
    fun hm hw h22 h21 h20 => ⟨(df_leaf (st := ⟨m0, Host.addrOf k⟩) hm).trans (apre_df h),
      rtIn_leaf hrt hS hX hA hregOk hm hw (by decide) (got_not_frame hrt hS hA rfl (by decide)) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1, fun a h => .inl h⟩,
      h22, h21, h20, xa_leaf h hS hA rfl hm hw fun _ _ => rfl, holeKept_of_match hm hA.wf rfl⟩
  have g22 : ∀ σ : List (Nat × Sym), sv σ 22 = .load 1 8 8 →
      (gOf σ (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0) 22).toNat =
        st.leaves.rowBytes := fun σ hσ => by
    rw [gOf, hσ]
    show ((entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0).load 1 8 8).toNat = _
    rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
  have g21 : ∀ σ : List (Nat × Sym), sv σ 21 = .bin .shl .W64 (.var 2) (.lit 3) →
      (gOf σ (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0) 21).toNat =
        8 * xs.length := fun σ hσ => by
    rw [gOf, hσ]
    show (BinOp.apply .shl .W64 (ag1 m0 (8 * xs.length) st.leaves.rowBytes 2) (BitVec.ofNat 64 3)).toNat = _
    rw [e8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64]
  have hin := cut_inRo h hS hA rfl rfl
  refine At2.walkRo hlift hp hA (by decide) hin (cuts := cuts) (jt := jumpTable code) (wEntryRo.trans wEntry) ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun s ⟨_, hcP, _⟩ => absurd hcP.1 fun h0 => by
      -- the zero row's panic: the row's bytes are positive (`LeafOk`)
      simp only [SBool.eval, Sym.eval] at h0
      rw [l8, and_self_apply, eq_apply, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h0
      omega,
    fun s ⟨hm, hc, hpc⟩ => ?_,
    fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the 32-bit `div`: both below `2^32`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 33) at hpc
    subst hpc
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval] at hc1
    rw [show (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0).vars 2 =
      ag1 m0 (8 * xs.length) st.leaves.rowBytes 2 from rfl, e8, l8, shr_or_eq_zero ha64 hb64] at hc1
    have h32 : 8 * xs.length < 2 ^ 32 ∧ st.leaves.rowBytes < 2 ^ 32 := of_decide_eq_true hc1
    obtain ⟨hq32, hr32⟩ := div32_apply _ _ h32.1 h32.2
    have hrax := hm.regs .rax _ wE33_regs.1
    have hrdx := hm.regs .rdx _ wE33_regs.2.1
    have hr8 := hm.regs .r8 _ wE33_regs.2.2
    simp only [Sym.eval] at hrax hrdx hr8
    rw [show (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0).vars 2 =
      ag1 m0 (8 * xs.length) st.leaves.rowBytes 2 from rfl, e8] at hrax
    rw [l8] at hr8
    refine Eventually.thenR hlift (step_divAcc (Or.inl rfl) (r := .r8) (i := 40) (j := 41) (placed_infix hp code33) hm
      (by rw [hrdx]; rfl) (by rw [hr8]; exact low32_ne h32.2 hb0)
      (by rw [hrax, hr8, hq32]; exact v40) (by rw [hrax, hr8, hr32]; exact v41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_thenRo hlift hp (wD33Ro.trans wD33) hA.wf (Cut.roSub (by decide) _ _ _) ⟨trivial, trivial⟩ (hin.rdRo _ _) (hin.wrRo _ _) (by rw [hps]) hms ⟨fun s'' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
    have h20 : (gOf σ33 (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0) 20).toNat =
        8 * xs.length / st.leaves.rowBytes := by
      show (UnOp.apply .trunc .W32 (ag1 m0 (8 * xs.length) st.leaves.rowBytes 40)).toNat = _
      rw [v40, trunc32_apply (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h32.1), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha64)]
    exact .done _ ⟨_, hA.nextF (B := c4) hm' hpc' (k0 := 18) (σ := σ33) (p := 3) (lim := limF)
      e33_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e33_cov h)) .inr)
      (hP4 hm' e33_ww (g22 σ33 rfl) (g21 σ33 rfl) h20)⟩
  · -- the 64-bit `div`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 27) at hpc
    subst hpc
    have hrax := hm.regs .rax _ wE27_regs.1
    have hrdx := hm.regs .rdx _ wE27_regs.2.1
    have hr8 := hm.regs .r8 _ wE27_regs.2.2
    simp only [Sym.eval] at hrax hrdx hr8
    rw [show (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0).vars 2 =
      ag1 m0 (8 * xs.length) st.leaves.rowBytes 2 from rfl, e8] at hrax
    rw [l8] at hr8
    refine Eventually.thenR hlift (step_divAcc (Or.inr rfl) (r := .r8) (i := 40) (j := 41) (placed_infix hp code27) hm
      (by rw [hrdx]; rfl) (by rw [hr8]; exact ofNat_ne hb64 hb0)
      (by rw [hrax, hr8, hq.1]; exact v40) (by rw [hrax, hr8, hq.2]; exact v41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_thenRo hlift hp (wD27Ro.trans wD27) hA.wf (Cut.roSub (by decide) _ _ _) ⟨trivial, trivial⟩ (hin.rdRo _ _) (hin.wrRo _ _) (by rw [hps]) hms ⟨fun s'' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
    have h20 : (gOf σ27 (entry.envAt k (ag1 m0 (8 * xs.length) st.leaves.rowBytes) m0) 20).toNat =
        8 * xs.length / st.leaves.rowBytes := by
      show (ag1 m0 (8 * xs.length) st.leaves.rowBytes 40).toNat = _
      rw [v40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha64)]
    exact .done _ ⟨_, hA.nextF (B := c4) hm' hpc' (k0 := 18) (σ := σ27) (p := 3) (lim := limF)
      e27_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e27_cov h)) .inr)
      (hP4 hm' e27_ww (g22 σ27 rfl) (g21 σ27 rfl) h20)⟩

/-- **From the entry to `c4`** (`aentry_stepR`). -/
theorem aentry_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) :
    Eventually (step1 Host.exe) (fun s =>
      ∃ g, AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c4 (P4 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g s)
      ⟨m0, Host.addrOf k⟩ :=
  aentry_stepR lift_step1 hp h hS

end

end

end ProverAsm.Commit.X64.Absorb
