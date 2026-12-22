module

public import ProverAsm.Bus.X64.Sort.InsBlocks.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.InsBlocks.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure03

/-!
# `insertion_sort_shift_left<&LeafBlock>`: the entry and the outer loop's head

`entry_step`: the slice's end and the step's pointers, then the outer loop's head at step `1`, the slice as it was.
`h_step`: `v[i - 1]` and `tmp = v[i]`, then their blocks' `offset`s as new regions.
-/

namespace ProverAsm.Bus.X64.Sort.InsBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure03

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wH := run code (jumpTable code) cuts h.i h.S

/-- The edge from the entry to `h`: the slice's end, the step's pointers at `1`. -/
def σE : List (Nat × Sym) :=
  [(18, .bin .add .W64 (.var 5) (.bin .mul .W64 (.var 4) (.lit 8))),
    (19, .bin .add .W64 (.var 5) (.lit 8)), (20, .var 5), (21, .lit 8)]

/-- The edge from `h` to `c`: `tmp`, `v[i - 1]`, their `offset`s' addresses. -/
def σH : List (Nat × Sym) :=
  [(22, .load 1 8 8), (23, .load 1 0 8), (24, .bin .add .W64 (.load 1 8 8) (.lit 32)),
    (25, .bin .add .W64 (.load 1 0 8) (.lit 32))]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {ps : List Nat} {key : Nat → Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the entry**: the outer loop's head at step `1`. -/
theorem entry_step (hp : Placed code k) (hpre : Pre rt S σ ps key m0) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 0 (Out S m0) (Hs m0 ps.length) h (PH rt σ ps key m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hsp := sortPre hpre
  have hA := entry_at (k := k) hsp (Nat.zero_le S)
  obtain ⟨hrt, hxs, hrsi, hn2, hend, -, -, hdf⟩ := pre_parts hsp
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wEntry.S0 [] = true := by decide +kernel
  obtain ⟨hinv, hv⟩ := leaf_fr hsp (Nat.zero_le S) usizeAt_local hA rfl hm hw (by decide) hrt.2.1 rfl hxs
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e5 : g0 m0 0 5 = reg m0 .rdi := g0_reg .rdi
  have e4 : g0 m0 0 4 = reg m0 .rsi := g0_reg .rsi
  have e20 : gOf σE (entry.envAt k (g0 m0 0) m0) 20 = reg m0 .rdi := e5
  have e19 : gOf σE (entry.envAt k (g0 m0 0) m0) 19 = reg m0 .rdi + BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (g0 m0 0 5) (BitVec.ofNat 64 8) = _
    rw [Coarsen.add64, e5]
  refine .done _ ⟨_, hA.next (B := h) hm hpc (σ := σE) (p := 1) (lim := []) (by decide +kernel)
    (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
      (show some (g0 m0 0 17, 8) = _ by rw [g0_17]) rfl (fun r b n hr hb => ?_)
      (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv, ?_⟩, 1, ps, ⟨le_rfl, by omega, ?_, ?_, rfl, rfl, outer_one key⟩, hv⟩⟩
  · have hr2 := regions_lt (B := h.toCut) hb
    have : r = 1 := by simp [h] at hr2; omega
    subst this
    have hb' : (some (gOf σE (entry.envAt k (g0 m0 0) m0) 20, 16) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    rw [e20, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨by decide, _, List.mem_cons_self, 0, by omega,
      by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
  · have h1 := regions_lt (B := h.toCut) hb
    have h2 := regions_lt (B := h.toCut) hb2
    simp [h] at h1 h2
    omega
  · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show gOf σE (entry.envAt k (g0 m0 0) m0) 20 = gOf σE (entry.envAt k (g0 m0 0) m0) 20 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show gOf σE (entry.envAt k (g0 m0 0) m0) 19 = gOf σE (entry.envAt k (g0 m0 0) m0) 20 + BitVec.ofInt 64 8
      rw [e19, e20]; rfl
  · show BinOp.apply .add .W64 (g0 m0 0 5) (BinOp.apply .mul .W64 (g0 m0 0 4) (BitVec.ofNat 64 8)) = _
    rw [Coarsen.add64, mul8, e5, e4]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
    omega
  · show gOf σE (entry.envAt k (g0 m0 0) m0) 19 = _
    rw [e19]
  · show g0 m0 0 5 = _
    rw [e5]; simp

/-- The slice's elements `i - 1` and `i`, read through region 1. -/
theorem slice_loads {c : Cut2} {i : Nat} {L : List Nat}
    (hi1 : 1 ≤ i) (hi : i < L.length) (h20 : g 20 = reg m0 .rdi + BitVec.ofNat 64 (8 * (i - 1)))
    (hb : (c.envAt k g st.data).regions[1]? = some (g 20, 16))
    (hv : ElemsAt UsizeAt 8 st.data.dmem (reg m0 .rdi) L) :
    (c.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 (L.getD (i - 1) 0) ∧
      (c.envAt k g st.data).load 1 8 8 = BitVec.ofNat 64 (L.getD i 0) := by
  refine ⟨Coarsen.load_usize hb ?_, Coarsen.load_usize hb ?_⟩
  · show UsizeAt st.data.dmem _ _
    rw [h20, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, getD0 (by omega)]
    exact hv (i - 1) (by omega)
  · show UsizeAt st.data.dmem _ _
    rw [h20, addr_add, show 8 * (i - 1) + 8 = 8 * i by omega, getD0 hi]
    exact hv i hi

/-- **The outer loop's head**: `v[i - 1]` and `tmp`, then their blocks' `offset`s. -/
theorem h_step (hp : Placed code k) (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) h (PH rt σ ps key m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 ps.length) c (PC rt σ ps key m0) g' st' ∧ g' 19 = g 19) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, hO, hv⟩ := hA.p
  obtain ⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩ := hO
  have hb1 : (h.envAt k g st.data).regions[1]? = some (g 20, 16) := rfl
  obtain ⟨hl0, hl8⟩ := slice_loads (k := k) (st := st) hi1 (by omega) h20 hb1 hv
  have hLi : L.getD i 0 < 2 ^ 64 := by rw [getD0 (by omega)]; exact (hv i (by omega)).1
  have hLp : L.getD (i - 1) 0 < 2 ^ 64 := by rw [getD0 (by omega)]; exact (hv (i - 1) (by omega)).1
  have hmi := mem_of_outer hdrop hperm (r := i) (by omega)
  have hmp := mem_of_outer hdrop hperm (r := i - 1) (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wH ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wH.S0 [] = true := by decide +kernel
  obtain ⟨hinv', hv'⟩ := leaf_fr (sortPre hpre) (Nat.zero_le S) usizeAt_local hA rfl hm hw (by decide) hinv
    hlen hv
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e24 : gOf σH (h.envAt k g st.data) 24 = off (BitVec.ofNat 64 (L.getD i 0)) 32 := by
    show BinOp.apply .add .W64 ((h.envAt k g st.data).load 1 8 8) (BitVec.ofNat 64 32) = _
    rw [Coarsen.add64, hl8]
  have e25 : gOf σH (h.envAt k g st.data) 25 = off (BitVec.ofNat 64 (L.getD (i - 1) 0)) 32 := by
    show BinOp.apply .add .W64 ((h.envAt k g st.data).load 1 0 8) (BitVec.ofNat 64 32) = _
    rw [Coarsen.add64, hl0]
  have hkey : ∀ x ∈ ps, (off (BitVec.ofNat 64 x) 32, 8) ∈ areas ps m0 := fun x hx => by
    simp only [areas, List.mem_cons, List.mem_map]
    exact .inr ⟨x, hx, rfl⟩
  refine .done _ ⟨_, hA.next (B := c) hm hpc (σ := σH) (p := 1) (lim := []) (by decide +kernel)
    (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
      (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
      (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, ⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩,
      hv', ofNat_toNat_of hLi hl8, ofNat_toNat_of hLp hl0, ?_, ?_⟩, rfl⟩
  · have hr3 := regions_lt (B := c.toCut) hb
    have : r = 1 ∨ r = 2 := by simp [c] at hr3; omega
    rcases this with rfl | rfl
    · have hb' : (some (gOf σH (h.envAt k g st.data) 24, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e24, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, hkey _ hmi, 0, le_rfl, by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
    · have hb' : (some (gOf σH (h.envAt k g st.data) 25, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e25, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, hkey _ hmp, 0, le_rfl, by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
  · have h1 := regions_lt (B := c.toCut) hb
    have h2 := regions_lt (B := c.toCut) hb2
    simp [c] at h1 h2 hro
    omega
  · simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [Env.base_eq (env := c.envAt k (gOf σH (h.envAt k g st.data)) st'.data)
        (b := gOf σH (h.envAt k g st.data) 24) (n := 8) rfl, e24]
      show (h.envAt k g st.data).load 1 8 8 = _
      rw [hl8]; exact off32_back _
    · rw [Env.base_eq (env := c.envAt k (gOf σH (h.envAt k g st.data)) st'.data)
        (b := gOf σH (h.envAt k g st.data) 25) (n := 8) rfl, e25]
      show (h.envAt k g st.data).load 1 0 8 = _
      rw [hl0]; exact off32_back _
  · show gOf σH (h.envAt k g st.data) 24 = off ((h.envAt k g st.data).load 1 8 8) 32
    rw [e24, hl8]
  · show gOf σH (h.envAt k g st.data) 25 = off ((h.envAt k g st.data).load 1 0 8) 32
    rw [e25, hl0]

end

end

end ProverAsm.Bus.X64.Sort.InsBlocks
