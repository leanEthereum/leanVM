module

public import ProverAsm.Bus.X64.ProductsInto.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.ProductsInto.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto

/-!
# `gkr::products_into`: the entry

The entry cut from `PIPre` (`entry_at`), and its walk through the prologue to the realignment
(`entry_step`): the local area, new at the edge, its base the realigned RSP.
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Coarsen
open ProverX64V3Clmul.Bus.GkrProductsInto

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S

/-- The entry's label regions. -/
abbrev elabs : List (Label × Nat) := gotLabs ["memcpy"] ++ [(".LCPI308_0", 32)]

section
variable [Host] {k : Nat} {S : Nat} {cur : List E} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 elabs

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 48 r

theorem g0_18 : g0 m0 18 = gotAddr "memcpy" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [elabs, gotLabs]⟩]
  rfl

theorem g0_19 : g0 m0 19 = tblAddr := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [elabs, gotLabs]⟩]
  rfl

/-- The table: its bytes, 32-aligned, apart from the stack and the slices. -/
theorem tbl_facts (hpre : PIPre S cur m0) :
    TableAt m0 S (".LCPI308_0", reduceNibbles ++ reduceNibbles) ∧
      RegionsApart [(tblAddr, 32)]
        [(reg m0 .rdi, 24 * cur.length), (reg m0 .rdx, 24 * (cur.length / 4))] := by
  obtain ⟨-, -, ⟨ht, hap⟩, -⟩ := pre_parts hpre
  refine ⟨ht _ (by simp [productsIntoRodata]), fun p hp => hap p ?_⟩
  obtain ⟨x, hx, h⟩ := hp
  exact ⟨x, by simp only [List.mem_singleton] at hx; subst hx; simp [tableRegions, productsIntoRodata,
    reduceNibbles], h⟩

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (gotAddr "memcpy", 8), (tblAddr, 32)] := by
  show [(g0 m0 17, 56), (g0 m0 18, 8), (g0 m0 19, 32)] = _
  rw [g0_17, g0_18, g0_19]

/-- The table's facts, unpacked. -/
theorem tbl_parts (hpre : PIPre S cur m0) :
    NoWrap tblAddr 32 ∧ Apart tblAddr 32 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Mapped m0.dmem tblAddr 32 ∧ tblAddr.toNat % 32 = 0 := by
  obtain ⟨⟨hb, ⟨hm, hnw, hap⟩, hal⟩, -⟩ := tbl_facts hpre
  simp only [List.length_append, reduceNibbles, List.length_cons, List.length_nil] at hm hnw hap
  exact ⟨hnw, hap, hm, by simpa [tableAlign] using hal⟩

/-- Each region of the entry: not wrapping, data memory, not outer memory; the frame apart from
the others. -/
theorem entry_wf (hpre : PIPre S cur m0) (hS : 48 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre hS
  obtain ⟨hgn, hga, -, -⟩ := got_facts hpre
  obtain ⟨htn, hta, htm, -⟩ := tbl_parts hpre
  have hgm : Mapped m0.dmem (gotAddr "memcpy") 8 := GotAt.mapped (pre_parts hpre).2.2.2.2.2.2.2.2.2.2 (by simp)
  have hr := entry_regions (k := k) (m0 := m0) (d := m0)
  unfold Apart at hga hta
  unfold NoWrap at hgn htn
  rw [rsp_sub_toNat hpre le_rfl] at hga hta
  refine ⟨fun r b n h => ?_, fun r b n h => ?_, fun r r' b b' n n' hro hne h h' => ?_⟩
  · rw [hr] at h
    match r, h with
    | 0, h => cases h; rw [h48]; omega
    | 1, h => cases h; exact hgn
    | 2, h => cases h; exact htn
  · rw [hr] at h
    match r, h with
    | 0, h => cases h; exact stack_mapped hpre (by rw [h48]; omega) (by rw [h48]; omega)
    | 1, h => cases h; exact hgm
    | 2, h => cases h; exact htm
  · rw [hr] at h h'
    have hro' : r ∉ [1, 2] := hro
    match r, r', h, h' with
    | 0, 1, h, h' => cases h; cases h'; rw [h48]; omega
    | 0, 2, h, h' => cases h; cases h'; rw [h48]; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => simp at hro'
    | 2, _, _, _ => simp at hro'

/-- **At the entry.** -/
theorem entry_at (hpre : PIPre S cur m0) (hS : 48 ≤ S) :
    At2 k m0 48 (Out S m0) (Hout cur m0) entry (fun _ d => d.df = false ∧ Mem S cur m0 d) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre hS
  obtain ⟨hgn, hga, -, -⟩ := got_facts hpre
  obtain ⟨htn, hta, -, -⟩ := tbl_parts hpre
  refine At2.entry2 (entry_wf hpre hS) (fun w hw i hi => ?_) (fun r b n h i hi => ?_)
    ⟨(pre_parts hpre).1, fun _ _ => rfl⟩
  · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_singleton] at hw
    subst hw
    have hb := entry_label_base (fsz := 48) (rest := []) (labs := elabs) (lw := gotWords 0 ["memcpy"])
      (ret := 0) (ro := [1, 2]) (m0 := m0) (k := k) (j := 0) (by decide)
    simp only [List.length_nil, Nat.add_zero] at hb
    show m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = _
    rw [hb, Nat.zero_add]
    exact GotAt.byte (pre_parts hpre).2.2.2.2.2.2.2.2.2.2 (by simp) hi
  · have h' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := h
    rw [entry_regions] at h'
    match r, h' with
    | 0, h' =>
      cases h'
      rw [Out_iff hpre hS, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
      omega
    | 1, h' => cases h'; exact (apart_stack hpre hga hgn hi).1
    | 2, h' => cases h'; exact (apart_stack hpre hta htn hi).1

/-- The realigned RSP. -/
def rspF : Sym :=
  .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551552)) (.lit 3584)

/-- The edge to `f`: the local area's base and the return slot's. -/
def σF : List (Nat × Sym) := [(20, rspF), (21, .bin .sub .W64 rspF (.lit 8))]

/-- **From the entry to the realignment.** -/
theorem entry_step (hp : Placed code k) (hpre : PIPre S cur m0) (hS : 3704 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 48 (Out S m0) (Hout cur m0) f (Base S cur m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre (by omega)
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  obtain ⟨hgn, hga, -, -⟩ := got_facts hpre
  obtain ⟨htn, hta, -, htal⟩ := tbl_parts hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entry.envAt k (g0 m0) m0
  have hl : rspF.eval env = ((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 3584 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 18446744073709551552)) (BitVec.ofNat 64 3584) = _
    rw [bsub, show env.base 0 = rspOf m0 - BitVec.ofNat 64 48 by
      show ((env.regions[0]?).map (·.1)).getD 0 = _; rw [entry_regions]; rfl]
    simp [BinOp.apply, low, ext]
  have hlok := locOk_realign hpre hS
  rw [← hl] at hlok
  obtain ⟨l, hl_def⟩ : ∃ l, rspF.eval env = l := ⟨_, rfl⟩
  rw [hl_def] at hlok
  have g20 : gOf σF env 20 = l := hl_def
  have g21 : gOf σF env 21 = l - BitVec.ofNat 64 8 := by
    show BinOp.apply .sub .W64 (rspF.eval env) (BitVec.ofNat 64 8) = _; rw [bsub, hl_def]
  have glow : ∀ j < 20, gOf σF env j = g0 m0 j := fun j hj => by
    interval_cases j <;> rfl
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hlok
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hreg : ∀ g' : Nat → BitVec 64, (f.regions g') =
      [(g' 17, 56), (g' 18, 8), (g' 19, 32), (g' 20, 3584), (g' 21, 8)] := fun _ => rfl
  have l8 : (l - BitVec.ofNat 64 8).toNat = l.toNat - 8 := rsp_sub (by omega)
  refine .done _ ⟨_, hA.next (B := f) hm hpc (σ := σF) (p := 3) (lim := [(0, 0, 48)])
    (by decide +kernel) ?_ ?_ ?_ ?_ ⟨?_, (hm.df).trans (pre_parts hpre).1, g20 ▸ hlok, by rw [g20, g21]⟩⟩
  · -- the local area and the return slot are new
    intro r hr b n hb
    have e17 := glow 17 (by omega)
    have e18 := glow 18 (by omega)
    have e19 := glow 19 (by omega)
    rw [g0_17] at e17
    rw [g0_18] at e18
    rw [g0_19] at e19
    have hb' := hb
    rw [hreg, e17, e18, e19, g20, g21] at hb'
    have other : ∀ r2 b2 n2, (f.regions (gOf σF env))[r2]? = some (b2, n2) →
        (b2, n2) = (rspOf m0 - BitVec.ofNat 64 48, 56) ∨ (b2, n2) = (gotAddr "memcpy", 8) ∨
          (b2, n2) = (tblAddr, 32) ∨ (r2 = 3 ∧ (b2, n2) = (l, 3584)) ∨
          (r2 = 4 ∧ (b2, n2) = (l - BitVec.ofNat 64 8, 8)) := fun r2 b2 n2 hb2 => by
      rw [hreg, e17, e18, e19, g20, g21] at hb2
      match r2, hb2 with
      | 0, hb2 => exact .inl (Option.some.inj hb2).symm
      | 1, hb2 => exact .inr (.inl (Option.some.inj hb2).symm)
      | 2, hb2 => exact .inr (.inr (.inl (Option.some.inj hb2).symm))
      | 3, hb2 => exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj hb2).symm⟩)))
      | 4, hb2 => exact .inr (.inr (.inr (.inr ⟨rfl, (Option.some.inj hb2).symm⟩)))
    match r, hb' with
    | 3, hb' =>
      cases hb'
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stack_fresh hpre (by omega) hk (b := l) (n := 3584)
        (by omega) (by omega)
      refine ⟨h1, h2, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide) h,
        fun _ i hi => .inl (h6 i hi)⟩
      rcases other r2 b2 n2 hb2 with e | e | e | ⟨rfl, -⟩ | ⟨-, e⟩ <;>
        (try simp only [Prod.mk.injEq] at e) <;> (try obtain ⟨rfl, rfl⟩ := e)
      · exact h3
      · exact h4
      · exact h5 hta htn
      · exact absurd rfl hne
      · unfold Apart; rw [l8]; omega
    | 4, hb' =>
      cases hb'
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stack_fresh hpre (by omega) hk
        (b := l - BitVec.ofNat 64 8) (n := 8) (by rw [l8]; omega) (by rw [l8]; omega)
      refine ⟨h1, h2, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide) h,
        fun _ i hi => .inl (h6 i hi)⟩
      rcases other r2 b2 n2 hb2 with e | e | e | ⟨-, e⟩ | ⟨rfl, -⟩ <;>
        (try simp only [Prod.mk.injEq] at e) <;> (try obtain ⟨rfl, rfl⟩ := e)
      · exact h3
      · exact h4
      · exact h5 hta htn
      · unfold Apart; rw [l8]; omega
      · exact absurd rfl hne
  · -- the return slot is 8 below the local area
    intro q hq
    simp only [f, List.mem_singleton] at hq
    subst hq
    show (f.envAt k (gOf σF env) st'.data).base 3 + BitVec.ofInt 64 (-8) =
      (f.envAt k (gOf σF env) st'.data).base 4 + BitVec.ofInt 64 0
    show gOf σF env 20 + BitVec.ofInt 64 (-8) = gOf σF env 21 + BitVec.ofInt 64 0
    rw [g20, g21, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- alignment
    have b3 : (f.envAt k (gOf σF env) st'.data).base 3 = l := g20
    have b2 : (f.envAt k (gOf σF env) st'.data).base 2 = tblAddr := by
      show gOf σF env 19 = _; rw [glow 19 (by omega), g0_19]
    intro q hq
    simp only [f, alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hal : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (f.envAt k (gOf σF env) st'.data).base r = b →
        b.toNat % 2 ^ n = 0 → n ≤ 6 →
        ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval (f.envAt k (gOf σF env) st'.data)).toNat < 1 :=
      fun r b n hb hbn hn => by
        show (BinOp.apply .and .W64 ((f.envAt k (gOf σF env) st'.data).base r + BitVec.ofInt 64 0)
          (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
        rw [hb]
        simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
          Nat.and_two_pow_sub_one_eq_mod]
        omega
    obtain ⟨hl64, -, -⟩ := hlok
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hal 3 l 6 b3 hl64 le_rfl
    · exact hal 3 l 5 b3 (by omega) (by omega)
    · exact hal 3 l 4 b3 (by omega) (by omega)
    · exact hal 2 _ 5 b2 htal (by omega)
    · exact hal 2 _ 4 b2 (by omega) (by omega)
  · -- the frame's writes
    intro a h
    rcases h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
    · exact .inr h
  · -- memory
    refine mem_leaf (hA.p.2) rfl hm hA.wf (lim := [(0, 0, 48)]) (by decide +kernel) fun a ha => ?_
    refine inLim_of (R := W S cur m0) (fun q hq b sz hb => ?_) (fun q hq b sz hb => ?_) ha
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [entry_regions] at hb
      cases hb
      show RangeIn (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 0) 48 _
      rw [BitVec.add_zero]
      exact rangeIn_scratch hpre (by rw [h48]; omega) (by rw [h48]; omega)
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [entry_regions] at hb
      cases hb
      show (rspOf m0 - BitVec.ofNat 64 48).toNat + 48 < 2 ^ 64
      rw [h48]; omega

end

end

end ProverAsm.Bus.X64.ProductsInto
