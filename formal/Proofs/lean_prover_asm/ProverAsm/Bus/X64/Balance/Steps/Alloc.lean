module

public import ProverAsm.Bus.X64.Balance.Steps.Base
public import ProverAsm.Bus.X64.Balance.Forms.State

/-!
# `prove_balance`'s part B: a call of the allocator

`StateB.alloc`: the state's facts across an allocation (`malloc`, `__rust_alloc`) that hands out a block of `n` bytes
or fails, the block added to `L` (`got`), the old blocks' bytes kept.

`alloc_stepB`: a call leaf that `leafOk A (.callTo c)` checks, into the allocator, is at `c.B` with `BaseB c.B Q'`, given, after the return with the runtime at `σ1` and the
blocks `got p n ++ L`: `c.B`'s regions from 7 within blocks and apart, its aliases, its bounds past `alignF` and `Q'`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Commit.X64 (unm_of_kept)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {σ : RtState} {L : List (BitVec 64 × Nat)}

/-- **The state's facts across an allocation**, entered at the frame's base with `Sr` bytes of stack, that hands
out the block of `n` bytes at `p` or fails (`p = 0`); the old blocks' bytes kept. -/
theorem StateB.alloc (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hs : StateB rt σ0 m0 a σ L d1) {σ1 : RtState}
    (hpost : RtPost rt Sr σ σ1 (fun _ ↦ False) d1 d2) {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hal : (p = 0 ∧ σ1.live = σ.live) ∨
      (p ≠ 0 ∧ Handed Sr σ σ1 (fun _ ↦ False) d1 d2 p n ∧ σ1.live = (p, n) :: σ.live)) :
    StateB rt σ0 m0 a σ1 (got p n ++ L) d2 ∧ ∀ q, InBlk L q → d2.dmem.get? q = d1.dmem.get? q := by
  obtain ⟨hrt, hk0, hB, hin⟩ := hs
  have hfr := hpost.2.2.2.1
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hkl : KeepsLive σ σ1 := fun b hb => by
    rcases hal with ⟨-, he⟩ | ⟨-, -, he⟩ <;> rw [he]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  have hown1 : ∀ q, σ1.own q → σ.own q ∨ d1.dmem.get? q = none := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact .inl h
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact h.elim
  have hblk : ∀ q, InBlk L q → d2.dmem.get? q = d1.dmem.get? q := fun q hq => hfr q fun hc => by
    obtain ⟨hsrc, hno, hmq⟩ := blk_byte hB hq
    rcases hc with hc | hc | hc | hc
    · exact hno hc
    · obtain ⟨-, hs⟩ := scratch_byte h hSr hd hc
      exact not_src (stack_entry h hs).1 (stack_entry h hs).2 hsrc
    · exact hc
    · rw [Option.isNone_iff_eq_none.mp hc] at hmq; cases hmq
  have hB1 : Blocks σ0 m0 σ1 d2 L := hB.step hkl hk fun x hx i hi ho => by
    have hq := inBlk_of hx (hB.2 x hx).2.1.2.1 hi
    obtain ⟨-, hno, hmq⟩ := blk_byte hB hq
    rcases hown1 _ ho with h | h
    · exact hno h
    · rw [h] at hmq; cases hmq
  refine ⟨⟨⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun q hq => ?_⟩, hk0.trans hk, ?_, ?_⟩, hblk⟩
  · rcases hown1 q hq with h | h
    · exact hrt.2.2 q h
    · exact .inr (unm_of_kept hk0 (by rw [h]; rfl))
  · unfold got
    split
    · exact hB1
    · rename_i hp0
      rcases hal with ⟨hp0', -⟩ | ⟨-, hH, hlv⟩
      · exact absurd hp0' hp0
      · refine hB.cons hn (fun i hi => ?_) ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
          (by rw [hlv]; exact List.mem_cons_self) hB1
        · rcases (hH.2.2 i hi).1 with h | h | h
          · exact .inl h
          · exact .inr h
          · exact h.elim
        · rcases (hH.2.2 i hi).1 with h | h | h
          · exact hrt.2.2 _ h
          · exact .inr (unm_of_kept hk0 h)
          · exact h.elim
  · intro q hq
    obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hin q hq)
    rcases hc with hc | hc | hc | hc
    · exact entry_not_own hrt hmq hnq hc
    · exact hsq (scratch_byte h hSr hd hc).2
    · exact hc
    · have := hk0 q hmq
      rw [Option.isNone_iff_eq_none.mp hc] at this
      cases this

end

/-- A call's ghost below 31, when its `σ` keeps them and its results' are from 31 on. -/
theorem gC_low [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hσ : keepsLow σ = true) (hex : (exOf res resM).all (fun j => decide (31 ≤ j)) = true) (env : Env)
    (d : MachineData) {j : Nat} (hj : j < 31) : gC σ res resM env d j = env.vars j := by
  have hres : res.find? (fun q => q.2 == j) = none := List.find?_eq_none.mpr fun q hq he => by
    have := List.all_eq_true.mp hex q.2 (List.mem_append_left _ (List.mem_map_of_mem hq))
    simp only [beq_iff_eq, decide_eq_true_eq] at he this
    omega
  have hresM : resM.find? (fun q => q.2.2 == j) = none := List.find?_eq_none.mpr fun q hq he => by
    have := List.all_eq_true.mp hex q.2.2 (List.mem_append_right _ (List.mem_map_of_mem hq))
    simp only [beq_iff_eq, decide_eq_true_eq] at he this
    omega
  unfold gC
  rw [hres, hresM]
  exact gOf_low hσ env hj

/-- A call's result register's ghost is the register after it. -/
theorem gC_rax [Kraken.Labels] (σ : List (Nat × Sym)) (j : Nat) (env : Env) (d : MachineData) :
    gC σ [(.rax, j)] [] env d j = reg d .rax := by
  unfold gC
  simp only [List.find?, beq_self_eq_true]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A call of the allocator** from `A` (its regions `rsF` then blocks'), with `BaseB A Q`, returning at `c.B` (its
regions `rsF` then blocks', born, nonempty): the callee's precondition from its
runtime's (`hPc`), its result a block of `n` bytes or null (`hQ`); at `c.B` with `BaseB c.B Q'`, given, after the
return with the runtime at `σ1` and the blocks `got (RAX) n ++ L`, the old blocks' bytes kept and the alignment of a
nonnull result: `c.B`'s regions from 7 within blocks and apart unless both are read-only, its aliases, its bounds
past `alignF` and `Q'`. -/
theorem alloc_stepB (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {A : Cut2}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st)
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) {c : CallB}
    {lf : Leaf} (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1)
    {l : Label} (hstop : lf.stop = .call l c.B.i)
    (hp7 : c.p = 7) (hcp : c.cp = [])
    {ext : List (Nat × Nat)} (hrs : c.B.rs = rsF ++ ext) (hpos : c.B.rs.all (0 < ·.2) = true)
    (hborn : (List.range' 7 (c.B.rs.length - 7)).all c.B.born.contains = true) {bx : List (Sym × Nat)}
    (hbd : c.B.bounds = alignF ++ bx)
    {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, Spec (Kraken.Labels.label! l) (Pc σ) (Qc σ))
    (hPc : ∀ σ, RtPre rt Sr σ st1.data → st1.data.df = false → Pc σ st1.data)
    {n : Nat} (hn : 0 < n) {al : BitVec 64 → Prop}
    (hQ : ∀ σ d2, Qc σ st1.data d2 → (∃ σ1, Allocated rt Sr σ σ1 st1.data d2 (reg d2 .rax) n al) ∧ d2.df = false)
    (hB : ∀ (st2 : MachineState) σ σ1 L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L →
      Q σ L g st.data → StateB rt σ0 m0 a σ1 (got (reg st2.data .rax) n ++ L) st2.data →
      (∀ q, InBlk L q → st2.data.dmem.get? q = st1.data.dmem.get? q) →
      (reg st2.data .rax ≠ 0 → al (reg st2.data .rax)) →
      (∀ r b nr, 7 ≤ r → (c.B.regions (c.ghosts A lf.S (A.envAt k g st.data) st2.data))[r]? = some (b, nr) →
        ∃ x ∈ got (reg st2.data .rax) n ++ L, x.1.toNat ≤ b.toNat ∧ b.toNat + nr ≤ x.1.toNat + x.2) ∧
      (∀ r r2 b nr b2 nr2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 →
        (c.B.regions (c.ghosts A lf.S (A.envAt k g st.data) st2.data))[r]? = some (b, nr) →
        (c.B.regions (c.ghosts A lf.S (A.envAt k g st.data) st2.data))[r2]? = some (b2, nr2) →
        (r ∉ c.B.ro ∨ r2 ∉ c.B.ro) → Apart b nr b2 nr2) ∧
      (∀ q ∈ c.B.aliases,
        q.1.eval (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) =
        (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ bx, (q.1.eval (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      Q' σ1 (got (reg st2.data .rax) n ++ L) (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c.B
      (BaseB rt S σ0 m0 a c.B Q') (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hlim, hlow, hex, hrsp⟩ := leafOk_call_low hok
  have hw := leafOk_call_within hok
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hA.p
  have hm := hl.1
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsF_eq]; rfl
  have hs1 := StateB.leaf h hS hA hreg hs hm hw (limOk_of hlim)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hpre := callee_rtPre h hSr hrsp1 hs1.2.1 hs1.1
  have he : callEntry (A.envAt k g st.data) lf.stop = some (Kraken.Labels.label! l) := by rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (fun m hm => (hspec σ m hm).mono fun _ h => .inl h) (hPc σ hpre (hm.df.trans hdf))
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := BaseB rt S σ0 m0 a c.B Q') (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.resolve_right id
  obtain ⟨⟨σ1, hpost, hres, -⟩, hdf2⟩ := hQ σ _ hq2
  obtain ⟨hs2, hkeep⟩ := StateB.alloc h hSr hrsp1 hs1 hpost hn
    (hres.imp id fun ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩)
  have hg : ∀ j < 31, c.ghosts A lf.S (A.envAt k g st.data) st2.data j = g j := fun j hj =>
    gC_low hlow hex _ _ hj
  obtain ⟨hblk, hap, hal, hbx, hq'⟩ := hB st2 σ σ1 L hs1 hreg hq hs2 hkeep
    (fun hne => (hres.resolve_left fun h => hne h.1).2.2.1)
  have hregB := regOkB_of h hA hrsA hlabA hg hrs hblk
  have h0B : (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (c.B.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hg 17 (by decide), base17 hA]
  refine ⟨rt_call_eff h hSr hA h0 hrsp1 hk1 hs1.1 hpost (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h)
      (fun r b n hr i hi => RegOk.bytes h hS hreg hs1.1 hs1.2.2.1 hr hi),
    (fun q hq => by rw [hcp] at hq; cases hq),
    hp7 ▸ freshB h hS hregB hs2.2.2.1 (fun q hq => by simpa using List.all_eq_true.mp hpos q hq)
      (fun r h7 hr => by simpa using List.all_eq_true.mp hborn r (List.mem_range'_1.mpr ⟨h7, by omega⟩)) hap,
    hal, fun q hq => ?_, hdf2, fun j hj => (hg _ (by omega)).trans (hargs j hj), σ1, _, hs2, hregB, hq'⟩
  rw [hbd] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact alignF_ok h hS h0B q hq
  · exact hbx q hq

end

end

end ProverAsm.Bus.X64.Balance.Steps
