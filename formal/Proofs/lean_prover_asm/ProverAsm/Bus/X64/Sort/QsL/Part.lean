module

public import ProverAsm.Bus.X64.Sort.QsL.An
public import ProverAsm.Bus.X64.Sort.Qs.Turn

/-!
# A Lomuto `quicksort`: the partition's state

`partition_lomuto_branchless_cyclic` on `v[1..n)`, the pivot `p` at `v[0]`: the slice after the pivot `ys` (`n - 1`
elements from `v + sz`) holds `M`, `Cyc` of the turns so far with the gap `gi` and the count `k`. A turn's cut (`tcut eq
last same`): of the equal partition (`eq`), on the slice's next element or the last, on the copy (`last`); the count at
the gap (`same`).

`TurnSt`: the gap's address (ghost 31), the next element's (ghost 44), the count (ghost 30), the pivot's key (ghost 33),
the copy `ys[0]` as the words ghosts `45` on (`CopyG`); before the last turn the end (ghost 32) and the loop's counters
(ghosts 34, 35); at the last the copy's address (ghost 37) and its counter (ghost 39). `to_turn`: a leaf into a turn's
cut.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-! ## The turns' cuts -/

variable (s : Shape) (eq last same : Bool)

theorem tcut_rs : (tcut s eq last same).rs =
    rs0 ++ [(31, if last then s.sz else 2 * s.sz)] ++ (if same then [] else [(36, s.sz)]) := by
  cases last <;> cases eq <;> rfl

theorem tcut_born : (tcut s eq last same).born = if same then [1] else [1, 2] := by
  cases last <;> cases eq <;> rfl

theorem tcut_dirty : (tcut s eq last same).dirty = frD := by
  cases last <;> cases eq <;> rfl

theorem tcut_bounds : (tcut s eq last same).bounds = s.bounds := by
  cases last <;> cases eq <;> rfl

theorem tcut_ro : (tcut s eq last same).ro = [] := by
  cases last <;> cases eq <;> rfl

theorem tcut_aliases : (tcut s eq last same).aliases =
    turnAl s same ++ (if last then [(.var 37, 0, 8)] else []) := by
  cases last <;> cases eq <;> simp [tcut, ml, me, tl, te, turn, last]

theorem tcut_rs0 : (tcut s eq last same).rs[0]? = some (17, 104) := by
  rw [tcut_rs]; rfl

/-- A turn's cut's writable bytes: the frame, region 1, region 2 unless the count is at the gap. -/
theorem limOf_tcut : limOf (tcut s eq last same) =
    [(0, 0, 96), (1, 0, if last then s.sz else 2 * s.sz)] ++ (if same then [] else [(2, 0, s.sz)]) := by
  unfold limOf
  rw [tcut_rs, tcut_ro]
  cases same <;> simp [rs0, List.zipIdx]

/-! ## The state -/

section
variable {α : Type} [Inhabited α]

/-- The copy `x`, as the words ghosts `45` on: some element `x`'s bytes. -/
def CopyG (s : Shape) (E : Elem α s.sz s.ko) (g : Nat → BitVec 64) (x : α) : Prop :=
  ∃ (d0 : DataMem) (a : BitVec 64), E.At d0 a x ∧
    ∀ t < s.sz, d0.get? (a + BitVec.ofNat 64 t) = some (byteOf (g (45 + t / 8)) (t % 8))

/-- **A turn's state**: the partition `Part` of `ys` so far `M`, `Cyc` with the gap `gi` and the count `k`; the gap's
address, the count, the pivot's key, the copy; before the last turn the next element, the end and the counters; at
the last the copy's address and its counter. -/
structure TurnSt [Kraken.Labels] (s : Shape) (E : Elem α s.sz s.ko) (rt : Runtime) (S L : Nat) (σ : RtState)
    (xs : List α) (m0 : MachineData) (eq last : Bool) (g : Nat → BitVec 64) (d : MachineData) (σc : RtState)
    (pre : List α) (p : α) (ys M : List α) (gi k : Nat) : Prop where
  part : Part E.At s.sz E.Le rt S L σ xs m0 eq g d σc pre p ys M
  cyc : Cyc (qOf s E eq p) ys M gi k
  piv : g 33 = BitVec.ofNat 64 (E.key p)
  copy : CopyG s E g (ys.getD 0 default)
  gap : g 31 = g 20 + BitVec.ofNat 64 (s.sz * (gi + 1))
  cnt : g 30 = BitVec.ofNat 64 k
  n44 : g 44 = g 31 + BitVec.ofNat 64 s.sz
  next : last = false → gi + 1 < ys.length ∧
    g 32 = g 20 + BitVec.ofNat 64 (s.sz * (ys.length + 1)) ∧ g 34 = BitVec.ofNat 64 (s.sz * (ys.length - 2 - gi)) ∧
    g 35 = BitVec.ofNat 64 (s.sz * (ys.length - 1 - gi))
  fin : last = true → gi + 1 = ys.length ∧ g 37 = g 17 + BitVec.ofNat 64 8 ∧ g 39 = BitVec.ofNat 64 s.sz

/-- At a turn's cut: the count at the gap when `same`, else its element at ghost 36. -/
def PT [Kraken.Labels] (s : Shape) (E : Elem α s.sz s.ko) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List α)
    (m0 : MachineData) (eq last same : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M gi k, TurnSt s E rt S L σ xs m0 eq last g d σc pre p ys M gi k ∧ (same = true ↔ k = gi) ∧
    (same = false → g 36 = g 20 + BitVec.ofNat 64 (s.sz * (k + 1)))

end

/-! ## Into a turn's cut -/

section
variable {s} [Host] {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat} {σ : RtState}
  {xs : List α} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

omit [Inhabited α] in
/-- The partition's length bound. -/
theorem part_len {eq : Bool} {g : Nat → BitVec 64} {d : MachineData} {σc : RtState} {pre : List α} {p : α}
    {ys M : List α} (hP : Part E.At s.sz E.Le rt S L σ xs m0 eq g d σc pre p ys M) :
    pre.length + (ys.length + 1) = xs.length := by
  simpa using hP.perm.length_eq

/-- **A leaf into a turn's cut** `tcut eq last same`, its ghosts the turn's state with the gap `gi` and the count
`k'`; the count's element (ghost 36) unless at the gap. -/
theorem to_turn (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {eq last same : Bool}
    (hpc : st'.pc = Host.addrOf (k + (tcut s eq last same).i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A (tcut s eq last same) 1 Sy lim = true) (hl : LimOk s.sz 96 xs m0 A g lim)
    {σc : RtState} {pre : List α} {p : α} {ys M : List α} {gi k' : Nat}
    (hT : TurnSt s E rt S L σ xs m0 eq last (gOf σ' (A.envAt k g st.data)) st'.data σc pre p ys M gi k')
    (hsame : same = true ↔ k' = gi)
    (h36 : same = false → gOf σ' (A.envAt k g st.data) 36 =
      gOf σ' (A.envAt k g st.data) 20 + BitVec.ofNat 64 (s.sz * (k' + 1))) :
    AtP s k S σ xs m0 (tcut s eq last same) (PT s E rt S L σ xs m0 eq last same) (gOf σ' (A.envAt k g st.data))
      st' := by
  set E0 := A.envAt k g st.data with hE0
  set g' := gOf σ' E0 with hg'
  set B := tcut s eq last same with hB
  have hP := hT.part
  have hcy := hT.cyc
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen := part_len hP
  have hgi : gi < ys.length := hcy.hg
  have hkg : k' ≤ gi := hcy.hk
  have hsz8 := hs.sz8
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval E0 = _; rw [sv_low2 hok (by decide)]; rfl
  have hrs := tcut_rs s eq last same
  have e20 : g' 20 = off (reg m0 .rdi) (s.sz * pre.length) := hP.v
  set n1 := if last then s.sz else 2 * s.sz with hn1
  have hroom : gi + (if last then 1 else 2) ≤ ys.length := by
    cases hl' : last
    · have := (hT.next hl').1; simp; omega
    · have := (hT.fin hl').1; simp; omega
  have hn1' : n1 = s.sz * (if last then 1 else 2) := by rw [hn1]; split <;> ring
  have m1 : s.sz * pre.length + s.sz * (gi + 1) + n1 ≤ s.sz * xs.length := by
    rw [hn1', ← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have m2 : s.sz * pre.length + s.sz * (k' + 1) + s.sz ≤ s.sz * xs.length := by
    rw [← Nat.mul_add, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have s31 : InSl s.sz xs m0 (g' 31) n1 :=
    ⟨s.sz * pre.length + s.sz * (gi + 1), m1, by rw [hT.gap, e20, off, addr_add]⟩
  have s36 : InSl s.sz xs m0 (g' 20 + BitVec.ofNat 64 (s.sz * (k' + 1))) s.sz :=
    ⟨s.sz * pre.length + s.sz * (k' + 1), m2, by rw [e20, off, addr_add]⟩
  have hreg : ∀ j, 1 ≤ j → ∀ b n, (B.regions g')[j]? = some (b, n) →
      (j = 1 ∧ b = g' 31 ∧ n = n1) ∨ (j = 2 ∧ same = false ∧ b = g' 36 ∧ n = s.sz) :=
    fun j hj b n hb => by
      rw [Cut.regions_get, hrs] at hb
      cases same
      · match j, hj, hb with
        | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | 2, _, hb => simp only [rs0] at hb; simp at hb; exact .inr ⟨rfl, rfl, hb.1.symm, hb.2.symm⟩
        | j + 3, _, hb => simp [rs0] at hb
      · match j, hj, hb with
        | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | j + 2, _, hb => simp [rs0] at hb
  have hborn : ∀ j, (j = 1 ∨ (j = 2 ∧ same = false)) → j ∈ B.born := fun j hj => by
    rw [tcut_born]
    rcases hj with rfl | ⟨rfl, rfl⟩
    · cases same <;> simp
    · simp
  have hn1p : 0 < n1 := by rw [hn1]; split <;> omega
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl (tcut_rs0 s eq last same) (tcut_dirty s eq last same) h17
    (fun j hj b n hb => ?_) (fun j j2 b n b2 n2 hj hj2 hne hb hb2 _ => ?_) (fun q hq => ?_)
    (bd_of hs hpre hS hA (tcut_rs0 s eq last same) (tcut_bounds s eq last same) h17 _)
    ⟨σc, pre, p, ys, M, gi, k', hT, hsame, h36⟩
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩
    · exact regOk_of_sl hpre s31 hn1p (hborn 1 (.inl rfl))
    · rw [h36 h2]; exact regOk_of_sl hpre s36 (by omega) (hborn 2 (.inr ⟨rfl, h2⟩))
  · have hk'g : same = false → k' < gi := fun h2 => by
      have : k' ≠ gi := fun e => by rw [← hsame] at e; rw [e] at h2; cases h2
      omega
    have t31 : (g' 31).toNat = (reg m0 .rdi).toNat + s.sz * pre.length + s.sz * (gi + 1) := by
      rw [hT.gap, e20, off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
    have t36 : same = false → (g' 36).toNat = (reg m0 .rdi).toNat + s.sz * pre.length + s.sz * (k' + 1) :=
      fun h2 => by rw [h36 h2, e20, off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
    have ap : same = false → s.sz * (k' + 1) + s.sz ≤ s.sz * (gi + 1) := fun h2 => by
      have := hk'g h2
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩ <;>
      rcases hreg j2 hj2 b2 n2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2', rfl, rfl⟩
    · exact absurd rfl hne
    · have := ap h2'; unfold Apart; rw [t31, t36 h2']; omega
    · have := ap h2; unfold Apart; rw [t31, t36 h2]; omega
    · exact absurd rfl hne
  · have hb : ∀ j b n, (B.regions g')[j]? = some (b, n) → (B.envAt k g' st'.data).base j = b :=
      fun j b n h => Env.base_eq h
    have b1 : (B.envAt k g' st'.data).base 1 = g' 31 := hb 1 _ _ (by rw [Cut.regions_get, hrs]; rfl)
    have z : BitVec.ofInt 64 0 = 0#64 := rfl
    rw [tcut_aliases] at hq
    simp only [turnAl, List.cons_append, List.nil_append, List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · show g' 44 = _
      rw [b1, hT.n44, BitVec.ofInt_natCast]
    · show s.leftA.eval _ = _
      rw [hs.hleft _ k' hT.cnt (by have := Nat.mul_le_mul_right xs.length hsz8; omega), z, BitVec.add_zero]
      cases hsm : same
      · exact ((hb 2 _ _ (by rw [Cut.regions_get, hrs, hsm]; rfl)).trans (h36 hsm)).symm
      · have : k' = gi := hsame.mp hsm
        subst this
        show g' 20 + _ = (B.envAt k g' st'.data).base 1
        rw [b1, hT.gap]
    · cases hl' : last
      · simp [hl'] at hq
      · simp only [hl', ↓reduceIte, List.mem_singleton] at hq
        subst hq
        show g' 37 = _
        rw [hb 0 _ _ (by rw [Cut.regions_get, hrs]; rfl), (hT.fin hl').2.1, h17]
        rfl

end

end

end ProverAsm.Bus.X64.Sort.QsL
