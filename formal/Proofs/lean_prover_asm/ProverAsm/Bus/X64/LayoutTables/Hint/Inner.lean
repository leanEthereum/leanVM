module

public import ProverAsm.Bus.X64.LayoutTables.Hint.Geo

/-!
# The inner chain's `size_hint`

`inner_spec`: on the ten words of `KECCAK_HEAD`'s iterator, `lanes("in")` and `out`, the function writes
`(79, Some(79))`: 18 names, 25 lanes, 36 output words.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Hint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The inner function. -/
def innerLabel : Label :=
  "_RNvXs_NtNtNtCskADBYZwJmSU_4core4iter8adapters5chainINtB4_5ChainIBO_INtNtB6_3map3MapINtNtNtBa_5slice4iter4IterReENCNvNtCs2L9M1WNSt1a_8verifier6layout14keccak_columnss0_0EIB14_INtNtNtBa_3ops5range5RangejENCNCB1O_00EEIB14_B2M_NCB1O_s1_0EENtNtNtB8_6traits8iterator8Iterator9size_hintB1S_"

/-- The inner chain's ten words. -/
def innerW (p q : Nat) : List Nat := [1, p, 2, 0, 25, q, q + 288, 1, 0, 36]

/-- Its precondition: 16 bytes of stack, the regions, the words, the two pointers not null. -/
def InnerPre (p q : BitVec 64) (m : MachineData) : Prop :=
  Geo 16 80 m ∧ (∀ i < 10, UsizeAt m.dmem (off (reg m .rsi) (8 * i)) ((innerW p.toNat q.toNat).getD i 0)) ∧
    p ≠ 0 ∧ q ≠ 0

/-- Its postcondition: `(79, Some(79))`, memory changed only on the stack and in the result. -/
def InnerPost (m m' : MachineData) : Prop :=
  Saved m m' ∧ UsizeAt m'.dmem (reg m .rdi + BitVec.ofNat 64 0) 79 ∧
    UsizeAt m'.dmem (reg m .rdi + BitVec.ofNat 64 8) 1 ∧ UsizeAt m'.dmem (reg m .rdi + BitVec.ofNat 64 16) 79 ∧
    SameOutside m.dmem m'.dmem (Wr 16 m) ∧ m'.df = m.df

/-- **The inner `size_hint` meets its contract.** -/
theorem inner_spec [Host] {k : Nat} (hp : Placed ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code k)
    (p q : BitVec 64) : Spec (Kraken.label! innerLabel) (InnerPre p q) InnerPost := by
  intro m ⟨hG, hw, hp0, hq0⟩
  rw [show Kraken.label! innerLabel = Host.addrOf (k + 0) from hp.label (by decide +kernel), Nat.add_zero]
  have hA := hG.entry_at (k := k) (F := 16) (le_refl _) (lw := chainI) (ret := 0) (fun w hm => by
    simp only [chainI, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl, _, rfl, hw 0 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 2 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 3 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 4 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 7 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 8 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 9 (by decide)⟩)
  change At2 k m 16 _ _ entryI _ _ _ at hA
  have hreg : (entryI.envAt k (entryG m 16 []) m).regions =
      [(fb 16 m, 16 + 8), (reg m .rdi, 24), (reg m .rsi, 80)] := entry_regions
  have hb2 : (entryI.envAt k (entryG m 16 []) m).base 2 = reg m .rsi := Env.base_eq (n := 80) (by rw [hreg]; rfl)
  -- the three words that are addresses
  have hld : ∀ i < 10, (entryI.envAt k (entryG m 16 []) m).load 2 (8 * i) 8 =
      BitVec.ofNat 64 ((innerW p.toNat q.toNat).getD i 0) := fun i hi =>
    load_of_bytes fun t ht => by rw [hb2]; exact bytes_of_usizeAt (hw i hi) t ht
  have h1 : (Sym.load 2 8 8).eval (entryI.envAt k (entryG m 16 []) m) = p :=
    (hld 1 (by decide)).trans (BitVec.ofNat_toNat 64 p |>.trans (BitVec.setWidth_eq p))
  have h5 : (Sym.load 2 40 8).eval (entryI.envAt k (entryG m 16 []) m) = q :=
    (hld 5 (by decide)).trans (BitVec.ofNat_toNat 64 q |>.trans (BitVec.setWidth_eq q))
  have h6 : (Sym.load 2 48 8).eval (entryI.envAt k (entryG m 16 []) m) = q + BitVec.ofNat 64 288 := by
    refine (hld 6 (by decide)).trans ?_
    show BitVec.ofNat 64 (q.toNat + 288) = _
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hd : DiffOk (some 288) (entryI.envAt k (entryG m 16 []) m) := fun n hn => by
    cases hn
    show (Sym.load 2 48 8).eval (entryI.envAt k (entryG m 16 []) m) -
      (Sym.load 2 40 8).eval (entryI.envAt k (entryG m 16 []) m) = _
    rw [h5, h6, BitVec.add_comm, BitVec.add_sub_cancel]
  refine At2.walk hp hA (cuts := []) (jt := jumpTable _) wI ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · exact absurd (h1.symm.trans ((zero_test _ hc.1).mp rfl)) hp0
  · exact absurd (h5.symm.trans ((zero_test _ hc.2.1).mp rfl)) hq0
  · exact absurd (h1.symm.trans ((zero_test _ hc.1).mp rfl)) hp0
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc i_exit
  have hst : ∀ o v, (o, v) ∈ [(0, 79), (8, 1), (16, 79)] → o + 8 ≤ 24 → v < 2 ^ 64 →
      UsizeAt st'.data.dmem (reg m .rdi + BitVec.ofNat 64 o) v := fun o v hmem ho hv =>
    stored_at (vs := []) hm hd nofun (List.all_eq_true.mp i_stored (o, v) hmem) (by rw [hreg]; rfl) ho hv
  refine .done _ ⟨e1, e2, e3, hst 0 79 (by simp) (by decide) (by decide), hst 8 1 (by simp) (by decide) (by decide),
    hst 16 79 (by simp) (by decide) (by decide), ?_, hm.df⟩
  exact (hm.sameOutside_within hA.wf (exitOk_within i_exit)).mono fun a h =>
    hG.lim (le_refl _) (by rw [hreg]; rfl) (by rw [hreg]; rfl) (by decide) h

end

end ProverAsm.Bus.X64.LayoutTables.Hint
