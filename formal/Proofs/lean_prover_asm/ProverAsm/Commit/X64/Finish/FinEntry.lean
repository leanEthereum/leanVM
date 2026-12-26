module

public import ProverAsm.Commit.X64.Finish.FinExit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Finish.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish

/-!
# `MerkleBuilder::finish`: the entry and the facts its cuts carry

The entry cut (`Cut2.entryGot`: the frame, the result, the builder, `realloc`'s GOT slot) from
`FinishPre` (`fentry_at`), and its walk (`fentry_step`): a panic unless the flags are initialized,
then the flags' loop head `h`. The facts: at `h` and `l` (`PFh`, `PFl`) the flags read so far set,
the runtime and the nodes' buffer as at the entry; after `realloc` (`PFrv`) its result.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderFinish
open ProverAsm.Bus.X64.Coarsen (load_usize df_leaf eq64)

set_option Elab.async false

@[expose] public section

sym_walk wfEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The nodes' buffer as at the entry. -/
def NpSame (st : Builder) (np : BitVec 64) (m0 d : MachineData) : Prop :=
  ∀ i < 32 * lenOf st, d.dmem.get? (np + BitVec.ofNat 64 i) = m0.dmem.get? (np + BitVec.ofNat 64 i)

/-- At `h`: the flags (ghosts 19, 20) initialized, the first `g 21` set. -/
def PFh [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (st : Builder) (np : BitVec 64) (fp : Option (BitVec 64 × Nat))
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtIn rt σ0 m0 (Xf st np) σ0 d ∧ NpSame st np m0 d ∧
    fp = some (g 19, (g 20).toNat) ∧ (g 21).toNat ≤ (g 20).toNat ∧
    ∀ i < (g 21).toNat, m0.dmem.get? (g 19 + BitVec.ofNat 64 i) ≠ some 0

/-- At `l`: as `h`, a flag left, the one at ghost 22. -/
def PFl [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (st : Builder) (np : BitVec 64) (fp : Option (BitVec 64 × Nat))
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PFh rt σ0 st np fp m0 g d ∧ (g 21).toNat < (g 20).toNat ∧ g 22 = g 19 + g 21

/-- After `realloc`: the builder's words (ghosts 24, 26, 27, 28), the tree, and `realloc`'s result
(ghost 23): null with the runtime's live blocks as they were, or the nodes' new buffer. -/
def PFrv [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (st : Builder) (np : BitVec 64) (fp : Option (BitVec 64 × Nat))
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 24).toNat = lenOf st ∧ g 26 = np ∧ (g 27).toNat = st.cut ∧
    (g 28).toNat = st.numLeaves ∧ st.finish.isSome ∧ (∃ f nf, fp = some (f, nf)) ∧
    ∃ σ1, RtIn rt σ0 m0 (Xf st np) σ1 d ∧ SameThreads σ0 σ1 ∧ ((g 23 = 0 ∧ σ1.live = σ0.live) ∨
      (g 23 ≠ 0 ∧ σ1.live = (g 23, 32 * lenOf st) :: σ0.live.erase (np, 32 * lenOf st) ∧
        BytesAt d.dmem (g 23) (bytesOf m0.dmem np (32 * lenOf st)) ∧ NoWrap (g 23) (32 * lenOf st) ∧
        (g 23).toNat % 16 = 0 ∧
        ∀ i < 32 * lenOf st, σ0.own (g 23 + BitVec.ofNat 64 i) ∨ Unm m0 (g 23 + BitVec.ofNat 64 i) ∨
          Xf st np (g 23 + BitVec.ofNat 64 i)))

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev fg0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 (gotLabs ["realloc"])

theorem fg0_17 : fg0 m0 17 = rspOf m0 - BitVec.ofNat 64 64 := by
  rw [fg0, entryG_low (by decide)]; rfl

theorem fg0_reg (r : Reg64) : fg0 m0 r.idx = m0.regs.get64 r := by
  rw [fg0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 64 r

theorem fg0_18 : fg0 m0 18 = gotAddr "realloc" := by
  unfold fg0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

/-- The entry's regions. -/
theorem fentry_regions {d : MachineData} :
    (entry.envAt k (fg0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 64, 72), (reg m0 .rdi, 40), (reg m0 .rsi, 328),
        (gotAddr "realloc", 8)] := by
  show [(fg0 m0 17, 72), (fg0 m0 5, 40), (fg0 m0 4, 328), (fg0 m0 18, 8)] = _
  rw [fg0_17, fg0_18, show (5 : Nat) = Reg64.rdi.idx from rfl, show (4 : Nat) = Reg64.rsi.idx from rfl,
    fg0_reg, fg0_reg]

/-- The regions of the entry, `h` and `rv`: the frame, the result, the builder, `realloc`'s slot. -/
theorem fregs_ok (h : FinishPre rt S lanes σ0 st np up ups fp m0) {b : BitVec 64} {n : Nat}
    (hb : (b, n) ∈ [(rspOf m0 - BitVec.ofNat 64 64, 72), (reg m0 .rdi, 40), (reg m0 .rsi, 328),
        (gotAddr "realloc", 8)]) :
    RegOk σ0 S m0 (Xf st np) 64 b n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr fun i hi => q_mineF h hi
  · exact .inr fun i hi => p_mine h hi
  · exact .inr fun i hi => got_mineF h (by simp [finishGot]) hi

/-- The entry's regions are `RegOk`. -/
theorem fentry_regOk (h : FinishPre rt S lanes σ0 st np up ups fp m0) {d : MachineData} {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : (entry.envAt k (fg0 m0) d).regions[r]? = some (b, n)) :
    RegOk σ0 S m0 (Xf st np) 64 b n := by
  rw [fentry_regions] at hr
  exact fregs_ok h (List.mem_of_getElem? hr)

/-- **The entry's environment is well formed.** -/
theorem fentry_wf (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S) :
    (entry.envAt k (fg0 m0) m0).WFRo := by
  have hrt := fpre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  obtain ⟨⟨hnwq, hapq⟩, -⟩ := fRs_off h (r := (reg m0 .rdi, cutTreeBytes)) List.mem_cons_self
  obtain ⟨⟨hnwp, happ⟩, -⟩ := fRs_off h (r := (reg m0 .rsi, builderBytes)) (by simp [builderRegions])
  have hqp := (fRs_pw h).1 (reg m0 .rsi, builderBytes) (by simp [builderRegions])
  obtain ⟨hgot, -⟩ := fpre_got h
  obtain ⟨-, hnwg, hapg, hareas⟩ := hgot.1 "realloc" (by simp [finishGot])
  have hgq := hareas (reg m0 .rdi, cutTreeBytes) (mem_fRsP List.mem_cons_self (by simp [cutTreeBytes]))
  have hgp := hareas (reg m0 .rsi, builderBytes) (mem_fRsP (by simp [builderRegions]) (by simp [builderBytes]))
  unfold NoWrap at hnwq hnwp hnwg
  unfold Apart at hapq happ hapg hgq hgp hqp
  rw [hlo] at hapq happ hapg
  simp only [cutTreeBytes, builderBytes] at hapq happ hgq hgp hqp hnwq hnwp
  refine wfro_of (fun x hx => ?_) (fun x hx i hi => ?_) ?_
  · rw [fentry_regions] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · unfold NoWrap; rw [h64]; omega
    · exact hnwq
    · exact hnwp
    · exact hnwg
  · obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hx
    exact ((fentry_regOk h hr).facts hrt hS (fun a => xf_off h) hi).1
  · rw [fentry_regions]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Apart, List.Pairwise.nil, and_true]
    rw [h64]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ h => h.elim⟩
    all_goals omega

/-- **At the entry.** -/
theorem fentry_at (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S) :
    AtF k m0 64 σ0 S (Xf st np) entry (fun _ d => d.df = false) (fg0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hgot, -⟩ := fpre_got h
  have hg : GotAt m0 S (fRsP m0 st np up ups fp) ["realloc"] := hgot.symbols (by simp [finishGot])
  exact At2.entry2 (fentry_wf h hS)
    (entryGot_words (rest := [(5, 40), (4, 328)]) (syms := ["realloc"]) (ret := 30)
      (fun _ hl _ hi => hg.byte hl hi))
    (fun r b sz hr i hi => ((fentry_regOk (k := k) (d := m0) h hr).facts (fpre_rt h) hS
      (fun a => xf_off h) hi).2) (fpre_df h)

omit [Host] in
/-- A byte of the nodes' buffer. -/
theorem xf_mem {i : Nat} (hi : i < 32 * lenOf st) (hnb : 32 * lenOf st < 2 ^ 64) :
    Xf st np (np + BitVec.ofNat 64 i) := by
  unfold Xf InRange
  rw [ProverAsm.Commit.X64.add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- The nodes' buffer is less than the address space. -/
theorem nb_lt (h : FinishPre rt S lanes σ0 st np up ups fp m0) : 32 * lenOf st < 2 ^ 64 := by
  obtain ⟨-, -, -, -, ⟨cap, -, -, -, -, -, hp0, -⟩, -, -, -, -, -, hnw, -⟩ := fpre_b h
  unfold NoWrap at hnw
  have : np.toNat ≠ 0 := fun h0 => hp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
  have h' : 32 * lenOf st ≤ 2 ^ 64 := by have := hnw; simp only [lenOf] at *; omega
  have h'' : np.toNat + 32 * lenOf st ≤ 2 ^ 64 := hnw
  omega

/-- The edge from the entry to `h`: the flags' buffer and count, the index 0. -/
def σfE : List (Nat × Sym) := [(19, .load 2 288 8), (20, .load 2 296 8), (21, .lit 0)]

/-- A panic is a stop. -/
theorem panic_stop {st : MachineState} {i : Nat} {env : Env}
    (hpc : Stop.Ok env k st (.call "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt" i)) : AtStop st :=
  ⟨_, by simp [stopEntries], hpc.1⟩

/-- **From the entry to `h`**, or a panic. -/
theorem fentry_step (hp : Placed code k) (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S) :
    Eventually (step1 Host.exe) (fun s => AtStop s ∨
      ∃ g, AtR k m0 64 σ0 S (Xf st np) fH (PFh rt σ0 st np fp m0) g s)
      ⟨m0, Host.addrOf k⟩ := by
  have hrt := fpre_rt h
  have hA := (fentry_at (k := k) h hS).toRel (rel := RelF σ0 (Xf st np))
  have hX : ∀ a, Xf st np a → ¬scratchRet m0 S a := fun a => xf_off h
  have hreg : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (entry.envAt k (fg0 m0) m0).regions[r]? = some (b, sz) → RegOk σ0 S m0 (Xf st np) 64 b sz :=
    fun r b sz hr => fentry_regOk h hr
  have hB := fpre_b h
  have hb2 : (entry.envAt k (fg0 m0) m0).regions[2]? = some (reg m0 .rsi, 328) := by
    rw [fentry_regions]; rfl
  have hbase := Env.base_eq hb2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wfEntry ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (panic_stop hpc)), fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hc1 := hc.1
  simp only [SBool.eval, Sym.eval, Bool.not_eq_false'] at hc1
  -- the flags are initialized
  obtain ⟨f, nf, hfp⟩ : ∃ f nf, fp = some (f, nf) := by
    cases hfp : fp with
    | none =>
      rw [hfp] at hB
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3⟩ := hB
      have : (entry.envAt k (fg0 m0) m0).load 2 304 4 = BitVec.ofNat 64 3 :=
        load_of_wordAt (by rw [hbase]; exact h3)
      rw [this] at hc1
      exact absurd hc1 (by decide)
    | some x => exact ⟨x.1, x.2, rfl⟩
  obtain ⟨-, h288, h296, -⟩ := bAt_some (hfp ▸ hB)
  have l288 : (entry.envAt k (fg0 m0) m0).load 2 288 8 = BitVec.ofNat 64 f.toNat := load_usize hb2 h288
  have l296 : (entry.envAt k (fg0 m0) m0).load 2 296 8 = BitVec.ofNat 64 nf := load_usize hb2 h296
  have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 64)]) (by decide +kernel)
  have hb0 : (entry.envAt k (fg0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 64, 72) := by
    rw [fentry_regions]; rfl
  have e20 : (gOf σfE (entry.envAt k (fg0 m0) m0) 20).toNat = nf := by
    show ((entry.envAt k (fg0 m0) m0).load 2 296 8).toNat = _
    rw [l296, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h296.1]
  have e19 : gOf σfE (entry.envAt k (fg0 m0) m0) 19 = f := by
    show (entry.envAt k (fg0 m0) m0).load 2 288 8 = _
    rw [l288, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e21 : (gOf σfE (entry.envAt k (fg0 m0) m0) 21).toNat = 0 := rfl
  refine .done _ (.inr ⟨_, hA.next (B := fH) hm hpc (σ := σfE) (p := 4)
    (lim := [(0, 0, 64)]) (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨(df_leaf hm).trans (fpre_df h), rtIn_leaf hrt hS hX hA hreg hm (lim := [(0, 0, 64)])
      (by decide +kernel) (by decide +kernel) (got_not_frame hrt hS hA rfl (by decide)) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1, fun a h => .inl h⟩,
      fun i hi => hso _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_, by rw [e19, e20]; exact hfp,
      by rw [e21]; omega, fun i hi => by rw [e21] at hi; omega⟩⟩)
  -- the frame is not the nodes' buffer
  exact hX _ (xf_mem hi (nb_lt h)) (scratch_ret (inLim_scratch hrt hS hA rfl (l := [(0, 0, 64)]) (by decide)
    ⟨q, hq, b, sz, hb, h1, h2⟩))

end

end

end ProverAsm.Commit.X64.Finish
