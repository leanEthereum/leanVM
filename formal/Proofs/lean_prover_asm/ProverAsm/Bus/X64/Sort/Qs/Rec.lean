module

public import ProverAsm.Bus.X64.Sort.Qs.Call

/-!
# The unstable quicksorts: the recursive call

After a partition the slice holds `pre ++ Lft ++ rest`, the left part `Lft` at `v` (ghost 20), the ancestor pivot
(ghost 23) as `AncOk` says. `quicksort` calls itself on `Lft` with the ancestor pivot:

- `anc_elem`: the ancestor pivot is an element at most every element of the loop's `cur`, in memory now;
- `rec_pre`: the callee's `QuicksortPre`, entered at the frame's base;
- `rec_mem`: after its `SortPost`, the slice holds `pre ++ ys ++ rest`, `ys` the sorted left part.
-/

namespace ProverAsm.Bus.X64.Sort.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Host] {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} {Le : α → α → Prop}
  {rt : Runtime} {S S' L F : Nat} {σ σc : RtState} {xs : List α} {m0 : MachineData}

/-- The entry's ancestor pivot, when given: its bytes apart from the slice and the stack, none of the runtime's. -/
theorem anc_facts (hpre : Pre At sz Le rt S L σ xs m0) (h0 : reg m0 .rdx ≠ 0) :
    (reg m0 .rdx).toNat + sz ≤ 2 ^ 64 ∧
      Apart (reg m0 .rdx) sz (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧ (∀ i < sz, ¬σ.own (off (reg m0 .rdx) i)) ∧
      GotApart (reg m0 .rdx) sz ∧ Apart (reg m0 .rdi) (sz * xs.length) (reg m0 .rdx) sz := by
  obtain ⟨hr1, hpw⟩ := hpre.1.2.2.1 h0
  obtain ⟨⟨hnw0, hap0⟩, hown, hgot⟩ := hr1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨hnw0, hap0, hown, hgot, by simpa using hpw⟩

/-- **The ancestor pivot's element** at the loop's state: the entry's, kept since; or the last of the done prefix.
Either is at most every element of `cur`. -/
theorem anc_elem (hloc : Local At sz) (hmap : ElemMapped At sz) (hpre : Pre At sz Le rt S L σ xs m0)
    {d : MachineData} (hrt : RtNow sz rt S σ xs m0 σc d) {g : Nat → BitVec 64} {pre cur : List α}
    (hloop : Loop At sz Le xs m0 g d pre cur) (h23 : g 23 ≠ 0) : ∃ p, At d.dmem (g 23) p ∧ ∀ y ∈ cur, Le p y := by
  obtain ⟨hv, hperm, hdone, -, -, hanc⟩ := hloop
  rcases hanc with h0 | ⟨-, ha, -, p, hp, hle⟩ | ⟨hpre0, ha⟩
  · exact absurd h0 h23
  · refine ⟨p, hloc _ _ _ _ hp fun t ht => ?_, hle⟩
    have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
    have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
    have hend := slice_end hpre.1.1
    obtain ⟨hnw, hap, hown, -, happ⟩ := anc_facts hpre (by rw [← ha]; exact h23)
    have hm := hmap _ _ _ hp
    unfold Apart at hap happ
    rw [rsp_sub hS0] at hap
    rw [ha] at hm ⊢
    have et : (reg m0 .rdx + BitVec.ofNat 64 t).toNat = (reg m0 .rdx).toNat + t := toNat_add_ofNat _ _ (by omega)
    refine hrt.2.2.1 _ fun h => ?_
    rcases h with h | h | h | h
    · exact hown t ht h
    · unfold scratch at h
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, et] at h
      omega
    · rw [inRange_iff (by omega), et] at h
      omega
    · have := hm t ht
      revert h this; cases m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 t) <;> simp
  · have hlen : 0 < pre.length := List.length_pos_iff.mpr hpre0
    have hx := hv (pre.length - 1) (by simp; omega)
    rw [List.getElem_append_left (by omega)] at hx
    exact ⟨_, by rw [ha]; exact hx, fun y hy => hdone.2 _ (List.getElem_mem _) y hy⟩

/-- **The recursive call's entry**: `quicksort` on the left part `Lft` of the loop's `cur = Lft ++ rest` at `v`
(RDI), its length (RSI), the ancestor pivot (RDX), a limit at most `L'` (ECX), entered at the frame's base `F` below
the entry's RSP with `S' + F ≤ S` bytes of stack. -/
theorem rec_pre (hloc : Local At sz) (hmap : ElemMapped At sz) (hpre : Pre At sz Le rt S L σ xs m0)
    (hS' : S' + F ≤ S) (hF : F % 16 = 0) {d : MachineData} (hrt : RtNow sz rt S σ xs m0 σc d)
    (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 F) {g : Nat → BitVec 64}
    {pre Lft rest : List α} (hloop : Loop At sz Le xs m0 g d pre (Lft ++ rest))
    (hrdi : reg d .rdi = g 20) (hrsi : (reg d .rsi).toNat = Lft.length) (hrdx : reg d .rdx = g 23) {L' : Nat}
    (hrcx : (reg d .rcx).toNat % 2 ^ 32 ≤ L') (hdf : d.df = false) :
    QuicksortPre rt S' σc At sz Le L' Lft d := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hend := slice_end hpre.1.1
  have hlb : sz * xs.length < 2 ^ 63 := hpre.1.1.2.2.2.2.2.1
  have hal := pre_align hpre.1.1
  obtain ⟨hv, hperm, hdone, e20, -, hanc⟩ := id hloop
  have hlen : pre.length + Lft.length + rest.length = xs.length := by
    have := hperm.length_eq; simp at this; omega
  have hmul : sz * pre.length + sz * Lft.length ≤ sz * xs.length := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have er : (rspOf d).toNat = (rspOf m0).toNat - F := by rw [hrsp, rsp_sub (by omega)]
  have hreg := hrt.region hpre hrsp hS' (j := pre.length) (n := Lft.length) (by omega)
  have ev : reg d .rdi = off (reg m0 .rdi) (sz * pre.length) := hrdi.trans e20
  have tv : (reg d .rdi).toNat = (reg m0 .rdi).toNat + sz * pre.length := by
    rw [ev, off, toNat_add_ofNat _ _ (by omega)]
  refine ⟨⟨hrt.rtPre hpre hk hrsp hS', ?_, hrsi, Nat.zero_le _, by rw [tv]; omega,
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hlb, ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩, hdf,
      by rw [er]; omega⟩, ?_, fun h0 => ?_, hrcx⟩
  · rw [ev]
    have := (ElemsAt.append.mp hv).2
    exact (ElemsAt.append.mp this).1
  · rw [List.mem_singleton] at hr
    subst hr
    rw [ev]
    exact ⟨hreg.1, fun i hi => hreg.2.1 i hi, hreg.2.2⟩
  · -- the ancestor pivot
    rw [hrdx]
    by_cases h23 : g 23 = 0
    · exact .inl h23
    · obtain ⟨p, hp, hle⟩ := anc_elem hloc hmap hpre hrt hloop h23
      exact .inr ⟨p, hp, fun x hx => hle x (List.mem_append_left _ hx)⟩
  · -- its region
    rw [hrdx] at h0 ⊢
    have hv0 : (reg m0 .rdi).toNat + sz * xs.length < 2 ^ 64 := hend
    rcases hanc with h | ⟨-, ha, -, p, hp, -⟩ | ⟨hpre0, ha⟩
    · exact absurd h h0
    · -- the entry's, outside the slice
      obtain ⟨hnw, hap, hown, hgot, happ⟩ := anc_facts hpre (by rw [← ha]; exact h0)
      rw [← ha] at hnw hap hown hgot happ
      unfold Apart at hap happ
      rw [rsp_sub hS0] at hap
      refine ⟨fun r hr => ?_, List.pairwise_pair.mpr ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [ev]; exact ⟨hreg.1, fun i hi => hreg.2.1 i hi, hreg.2.2⟩
        · refine ⟨⟨hnw, ?_⟩, fun i hi ho => ?_, hgot⟩
          · show Apart (g 23) sz (rspOf d - BitVec.ofNat 64 S') (S' + 8)
            unfold Apart; rw [rsp_sub (by rw [er]; omega), er]; omega
          · rcases hrt.2.2.2.1 _ ho with h | h
            · exact hown i hi h
            · have := hmap _ _ _ hp i hi
              revert h this; simp [off]
      · show Apart (reg d .rdi) (sz * Lft.length) (g 23) sz
        unfold Apart; rw [tv]; omega
    · -- the last of the prefix
      have hl : 0 < pre.length := List.length_pos_iff.mpr hpre0
      have hr1 := hrt.region hpre hrsp hS' (j := pre.length - 1) (n := 1) (by omega)
      rw [Nat.mul_one] at hr1
      have hle1 := Nat.mul_le_mul_left sz (show pre.length - 1 ≤ xs.length by omega)
      have tl : (g 23).toNat = (reg m0 .rdi).toNat + sz * (pre.length - 1) := by
        rw [ha, off, toNat_add_ofNat _ _ (by omega)]
      have hsp : sz * (pre.length - 1) + sz = sz * pre.length := by
        rw [← Nat.mul_succ]; congr 1; omega
      refine ⟨fun r hr => ?_, List.pairwise_pair.mpr ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [ev]; exact ⟨hreg.1, fun i hi => hreg.2.1 i hi, hreg.2.2⟩
        · rw [ha]; exact ⟨hr1.1, fun i hi => hr1.2.1 i hi, hr1.2.2⟩
      · show Apart (reg d .rdi) (sz * Lft.length) (g 23) sz
        unfold Apart; rw [tv, tl]; omega


/-- **After the recursive call**: the left part sorted as `ys` (the callee's `SortPost`), the prefix and the rest as
they were. -/
theorem rec_mem (hloc : Local At sz) (hpre : Pre At sz Le rt S L σ xs m0) {c : Nat} {d1 d2 : MachineData}
    (hrt : RtNow sz rt S σ xs m0 σc d1) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 c) (hS' : S' + c ≤ S)
    (hk : KeptRel (rtRel σ.own) m0.dmem d1.dmem) {σc' : RtState} {pre Lft rest ys : List α}
    (hlen : (pre ++ Lft ++ rest).length = xs.length) (hv : ElemsAt At sz d1.dmem (reg m0 .rdi) (pre ++ Lft ++ rest))
    (hpost : RtPost rt S' σc σc' (InRange (off (reg m0 .rdi) (sz * pre.length)) (sz * Lft.length)) d1 d2)
    (hys : ElemsAt At sz d2.dmem (off (reg m0 .rdi) (sz * pre.length)) ys) (hyl : ys.length = Lft.length) :
    ElemsAt At sz d2.dmem (reg m0 .rdi) (pre ++ ys ++ rest) := by
  have hend := slice_end hpre.1.1
  have hl : pre.length + Lft.length + rest.length = xs.length := by
    have := hlen; simp at this; omega
  have hmul : sz * pre.length + sz * Lft.length + sz * rest.length = sz * xs.length := by
    rw [← Nat.mul_add, ← Nat.mul_add, hl]
  -- a slice byte outside the left part
  have keep : ∀ i, i < sz * xs.length → ¬(sz * pre.length ≤ i ∧ i < sz * pre.length + sz * Lft.length) →
      d2.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = d1.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) :=
    fun i hi hn => hrt.keep hpre hrsp hS' hk hpost (by
      unfold Sl; rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega) fun h => hn (by
      rw [inRange_iff (by rw [off, toNat_add_ofNat _ _ (by omega)]; omega), off, toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega)
  obtain ⟨hpl, hr⟩ := ElemsAt.append.mp hv
  obtain ⟨hp, -⟩ := ElemsAt.append.mp hpl
  refine ElemsAt.append.mpr ⟨ElemsAt.append.mpr ⟨ElemsAt.of_eq hloc hp fun i hi => keep i (by omega) (by omega),
    by rw [hyl] at *; exact hys⟩, ?_⟩
  rw [show (pre ++ ys).length = (pre ++ Lft).length by simp [hyl]]
  refine ElemsAt.of_eq (d' := d2.dmem) hloc hr fun i hi => ?_
  have hi' : i < sz * rest.length := hi
  have e : off (reg m0 .rdi) (sz * (pre ++ Lft).length) + BitVec.ofNat 64 i =
      reg m0 .rdi + BitVec.ofNat 64 (sz * pre.length + sz * Lft.length + i) := by
    rw [off, addr_add]; simp [Nat.mul_add]
  rw [e]
  exact keep _ (by omega) (by omega)

end

end

end ProverAsm.Bus.X64.Sort.Qs
