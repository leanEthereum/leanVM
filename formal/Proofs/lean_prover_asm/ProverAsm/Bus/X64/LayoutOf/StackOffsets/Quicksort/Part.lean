module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Virt
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.PartMath

/-!
# `quicksort`'s partition loop: its facts

At the loop's head `v` holds `A ++ cur ++ B` (`Sub`), `cur` of at least `33` words at ghost 22, the
limit `ℓ ≤ L` at ghost 25, the ancestor pivot at ghost 24 (`Anc`): `LF`. Sorting `cur` in place
sorts `xs`, so a call that writes only `cur`'s words and the scratch and leaves `cur` sorted ends the
function's work on `v` (`usizes_mid`, `v_out_kept`).

The kit: a cut's regions from `rs0` on (`regs_of`), the ancestor's word (`mine_anc`), the callees'
preconditions on `cur` (`median3_pre`, `drift_pre`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

/-- The ancestor pivot (ghost 24): none, or the entry's, at most every word of `cur`. -/
def Anc (m0 : MachineData) (sizes cur : List Nat) (g : Nat → BitVec 64) : Prop :=
  g 24 = 0 ∨ (g 24 = reg m0 .r9 ∧ ∃ a, UsizeAt m0.dmem (reg m0 .r9) a ∧ a < sizes.length ∧
    ∀ x ∈ cur, KeyLe sizes a x)

/-- **The loop's facts**: the closure, `cur` at ghost 22 (`Sub`), at least `33` words, the limit
`ℓ ≤ L` at ghost 25, the ancestor. -/
def LF [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 e c g ∧ Sub m0 sizes xs A cur B g d ∧ 33 ≤ cur.length ∧ g 25 = BitVec.ofNat 64 ℓ ∧
    ℓ < 2 ^ 32 ∧ ℓ ≤ L ∧ Anc m0 sizes cur g

/-- The facts at the loop's head (`lp`): the second and third candidates' addresses, `cur`'s words
`4 (n / 8)` and `7 (n / 8)` (ghosts 45, 46). -/
def PLP [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF L ℓ m0 sizes xs A cur B e c g d ∧
    g 45 = g 22 + BitVec.ofNat 64 (8 * (4 * (cur.length / 8))) ∧
    g 46 = g 22 + BitVec.ofNat 64 (8 * (7 * (cur.length / 8)))

/-- A size's address. -/
abbrev szA (sp : BitVec 64) (x : Nat) : BitVec 64 := sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8

/-- The facts after the candidates' bounds checks (`md`, below `64` words): the three candidates'
sizes' addresses (ghosts 47 to 49), the first two (50, 51), `sizes`' length (44). -/
def PMD [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLP L ℓ m0 sizes xs A cur B e c g d ∧ cur.length < 64 ∧ 1 ≤ ℓ ∧
    g 44 = BitVec.ofNat 64 sizes.length ∧
    g 47 = szA sp (cur.getD 0 0) ∧ g 48 = szA sp (cur.getD (4 * (cur.length / 8)) 0) ∧
    g 49 = szA sp (cur.getD (7 * (cur.length / 8)) 0) ∧ g 50 = BitVec.ofNat 64 (cur.getD 0 0) ∧
    g 51 = BitVec.ofNat 64 (cur.getD (4 * (cur.length / 8)) 0)

/-- The pivot's address (ghost 26): `cur`'s word `pp`. -/
def Piv (cur : List Nat) (pp : Nat) (g : Nat → BitVec 64) : Prop :=
  pp < cur.length ∧ g 26 = g 22 + BitVec.ofNat 64 (8 * pp)

/-- The facts after `median3_rec` (`m3r`): the pivot's address, `e` (ghost 53). -/
def PM3 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF L ℓ m0 sizes xs A cur B e c g d ∧ 1 ≤ ℓ ∧ (∃ pp, Piv cur pp g) ∧ g 53 = e

/-- The facts after eager `drift::sort` (`d0`): `v` sorted. -/
def PD0 (m0 : MachineData) (sizes xs : List Nat) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  UsizesAt d.dmem (reg m0 .rdi) (keySort sizes xs)

/-- The facts at the pivot's choice (`pk`). -/
def PPK [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF L ℓ m0 sizes xs A cur B e c g d ∧ 1 ≤ ℓ ∧ ∃ pp, Piv cur pp g

/-! ## `v`'s words outside `cur` -/

/-- **`cur`'s words replaced**: `v` holds `A ++ M ++ B` in `d`, and `d'` has `M'` in `M`'s place and
`d`'s bytes elsewhere. -/
theorem usizes_mid {d d' : DataMem} {b : BitVec 64} {A M M' B : List Nat}
    (hv : UsizesAt d b (A ++ M ++ B)) (hlen : M'.length = M.length)
    (hk : ∀ i < 8 * (A ++ M ++ B).length, (i < 8 * A.length ∨ 8 * (A.length + M.length) ≤ i) →
      d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i))
    (hm : UsizesAt d' (b + BitVec.ofNat 64 (8 * A.length)) M') : UsizesAt d' b (A ++ M' ++ B) := by
  have hnw := hv.1
  unfold NoWrap at hnw
  simp only [List.length_append] at hnw hk
  obtain ⟨hAM, hB⟩ := UsizesAt.split hv
  obtain ⟨hA, -⟩ := UsizesAt.split hAM
  have hA' : UsizesAt d' b A := StackOffsets.UsizesAt.of_eq hA fun i hi => hk i (by omega) (.inl hi)
  have hB' : UsizesAt d' (b + BitVec.ofNat 64 (8 * (A ++ M').length)) B := by
    rw [List.length_append, hlen]
    simp only [List.length_append] at hB
    refine StackOffsets.UsizesAt.of_eq hB fun i hi => ?_
    rw [addr_add]
    exact hk _ (by omega) (.inr (by omega))
  refine UsizesAt.append (UsizesAt.append hA' hm (by
    unfold NoWrap; simp only [List.length_append, hlen]; omega)) hB' (by
    unfold NoWrap; simp only [List.length_append, hlen]; omega)

/-- `cur`'s word `i`, `v`'s word `|A| + i`. -/
theorem cur_addr {v0 : BitVec 64} {a i : Nat} :
    v0 + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * i) = v0 + BitVec.ofNat 64 (8 * (a + i)) := by
  rw [addr_add, Nat.mul_add]

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **`v`'s bytes outside a range of its words** across a change of memory: what changed is the
runtime's, stack, unmapped, or that range's or the scratch's. -/
theorem v_out_kept (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {d d' : DataMem} {R : BitVec 64 → Prop} (hso : SameOutside d d' R) (hk : Kept m0.dmem d)
    {a m : Nat} (hm : 0 < m) (ham : a + m ≤ xs.length)
    (hR : ∀ x, R x → σ.own x ∨ scratchRet m0 S x ∨
      InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * a)) (8 * m) x ∨
      InRange (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) x ∨ (d.get? x).isNone)
    {i : Nat} (hi : i < 8 * xs.length) (hout : i < 8 * a ∨ 8 * (a + m) ≤ i) :
    d'.get? (reg m0 .rdi + BitVec.ofNat 64 i) = d.get? (reg m0 .rdi + BitVec.ofNat 64 i) := by
  have hvs : VS m0 (reg m0 .rdi + BitVec.ofNat 64 i) := v_vs hpre hi
  have hnwv := (v_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  refine hso _ fun h => ?_
  rcases hR _ h with h | h | h | h | h
  · exact (VS.ok hpre hvs).1 h
  · exact (VS.ok hpre hvs).2.1 h
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact v_not_piece hpre (o' := 0) (m' := (reg m0 .rcx).toNat) (by
      obtain ⟨-, -, -, -, -, -, -, h48, -⟩ := pre_parts hpre; omega) (by simp) hi (by
        rw [show 8 * 0 = 0 from rfl, BitVec.add_zero]; exact h)
  · have := hk _ (VS.mapped hpre hvs)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-! ## The regions -/

/-- **A cut's regions** from `rs0` on: each further region `RegionOk`, the born ones apart. -/
theorem regs_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (hrs : B.rs.take 5 = rs0)
    (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro ∧ 4 ∈ B.ro) (hb5 : ∀ r ∈ B.born, 5 ≤ r)
    (hext : ∀ r, 5 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → RegionOk σ S m0 B r b n)
    (hap : ∀ r r2 b b2 n n2, r < r2 → r ∈ B.born → r2 ∈ B.born → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → Apart b n b2 n2) :
    RegsOk σ S m0 B g ∧ BornApart B g := by
  refine ⟨fun r b n hbr => ?_, fun r r2 b b2 n n2 hne hr hr2 hb hb2 => ?_⟩
  · by_cases hr : r < 5
    · exact rs0_ok hpre hrs hro (by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          exact absurd (hb5 _ h) (by decide)) e17 hclo hr hbr
    · exact hext r (by omega) b n hbr
  · rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hap r r2 b b2 n n2 h hr hr2 hb hb2
    · exact Apart.symm' (hap r2 r b2 b n2 n h hr2 hr hb2 hb)

/-- **A born region of `cur`'s words `[j, j + m)`.** -/
theorem cur_born (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {r : Nat}
    {A cur B' : List Nat} (hperm : (A ++ cur ++ B').Perm xs) {j m : Nat} (hro : r ∉ B.ro)
    (hb : r ∈ B.born) (hm : 0 < m) (h : j + m ≤ cur.length) :
    RegionOk σ S m0 B r (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) + BitVec.ofNat 64 (8 * j)) (8 * m) := by
  have hlen : (A ++ cur ++ B').length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  rw [cur_addr]
  exact v_born hpre hro hb hm (by omega)

/-- **The ancestor's word**, the function's own. -/
theorem mine_anc (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (h0 : reg m0 .r9 ≠ 0) {i : Nat}
    (hi : i < 8) : Mine σ S m0 (reg m0 .r9 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hn, -, -, -, -, -, -, -, -, hanc, ⟨hreg, hpw⟩, -⟩ := pre_parts hpre
  have ha8 : ancRegion (reg m0 .r9) = [(reg m0 .r9, 8)] := by
    unfold ancRegion; exact ite_eq_right_iff.mpr fun h => absurd h h0
  have hin : (reg m0 .r9, 8) ∈ rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9) :=
    List.mem_append_right _ (by rw [ha8]; exact List.mem_singleton_self _)
  obtain ⟨hoff, hown⟩ := hreg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin))
  have hpw' := List.pairwise_cons.mp hpw
  have hpw'' := List.pairwise_cons.mp hpw'.2
  have hv : Apart (reg m0 .r9) 8 (reg m0 .rdi) (8 * (reg m0 .rsi).toNat) := by
    have := hpw'.1 _ (List.mem_cons_of_mem _ hin); unfold Apart at this ⊢; rw [hn]; simp only at this; omega
  have hs : Apart (reg m0 .r9) 8 (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) := by
    have := hpw''.1 _ hin; unfold Apart at this ⊢; simp only at this; omega
  obtain ⟨p, hu⟩ : ∃ p, UsizeAt m0.dmem (reg m0 .r9) p := by
    rcases hanc with h | ⟨p, hp, -⟩
    · exact absurd h h0
    · exact ⟨p, hp⟩
  exact mine_of hpre hoff hown (fun j hj => by rw [Coarsen.bytes_of_usizeAt hu j hj]; rfl) hv hs hi

/-- The ancestor's word, where the function's own bytes are kept. -/
theorem anc_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (h0 : reg m0 .r9 ≠ 0) {d : DataMem}
    (hk : Keeps σ S m0 d) {a : Nat} (ha : UsizeAt m0.dmem (reg m0 .r9) a) : UsizeAt d (reg m0 .r9) a :=
  Coarsen.UsizeAt.of_eq ha fun _ hi => hk _ (mine_anc hpre h0 hi)

/-- A word of `cur` is a word of `xs`: an index of `sizes`, below `2^64`. -/
theorem cur_word (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A cur B : List Nat}
    (hperm : (A ++ cur ++ B).Perm xs) {x : Nat} (hx : x ∈ cur) : x < sizes.length ∧ x < 2 ^ 64 :=
  word_ok hpre (hperm.mem_iff.mp (by simp [hx]))

/-- `cur` has no repeated word. -/
theorem cur_nodup (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A cur B : List Nat}
    (hperm : (A ++ cur ++ B).Perm xs) : cur.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp (hperm.nodup_iff.mpr (pre_parts hpre).2.2.2.2.1)).1).2.1

/-- A callee's stack, `S'` bytes below the frame's base, is apart from the GOT slot. -/
theorem got_callee (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {S' : Nat} (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) :
    Apart (gotAddr "memcpy") 8 (rspOf d - BitVec.ofNat 64 S') (S' + 8) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hgot, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h := (hgot.1 "memcpy" (by simp [sortGot])).2.2.1
  have h128 := Coarsen.rsp_sub (x := rspOf m0) (n := 128) (by omega)
  unfold Apart at h ⊢
  rw [Coarsen.rsp_sub hS0] at h
  rw [hd, Coarsen.rsp_sub (by rw [h128]; omega), h128]
  omega

/-- **Eager `drift::sort`'s precondition** on `cur`, the scratch, the closure `e` in R9. -/
theorem drift_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {S' : Nat} (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ d.dmem) (hdf : d.df = false) (hkeep : Keeps σ S m0 d.dmem) {A cur B : List Nat}
    (h0 : 0 < cur.length) (hv : UsizesAt d.dmem (reg m0 .rdi) (A ++ cur ++ B))
    (hperm : (A ++ cur ++ B).Perm xs) (hrdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length))
    (hrsi : reg d .rsi = BitVec.ofNat 64 cur.length) (hrdx : reg d .rdx = reg m0 .rdx)
    (hrcx : reg d .rcx = reg m0 .rcx) (hr8 : (reg d .r8).toNat % 256 ≠ 0) (hr9 : reg d .r9 = e) :
    DriftSortPre rt S' σ true sizes cur c sp d := by
  obtain ⟨-, -, hn, hlt, -, hms, hk48, h48, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  obtain ⟨hin, hrs, hpw⟩ := cur_rs hpre h0 hperm
  have hsub : [(reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * cur.length),
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat), (sp, 8 * sizes.length), (e, 8), (c, 16)].Sublist
      ((reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * cur.length) ::
        (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0) :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  unfold DriftSortPre
  simp only [hrdi, hrsi, hrdx, hrcx, hr9]
  refine ⟨callee_rtPre hpre hS' hd hk hinv, (UsizesAt.split (UsizesAt.split hv).1).2, ?_,
    fun x hx => (cur_word hpre hperm hx).1, cur_nodup hpre hperm, fun i hi => hk _ (hms i hi),
    by omega, h48, fun _ => hr8, clos_of hpre hkeep,
    callee_regions hpre hS' hd (fun x hx => hrs x (hsub.subset hx)) (hpw.sublist hsub),
    got_cur hpre h0 hperm hkeep (got_callee hpre hS' hd) fun x hx => ?_, hdf, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl rfl
    · exact .inr (hin x (List.Sublist.subset (.cons_cons _ (.cons_cons _ (.cons_cons _
        (.cons_cons _ (List.nil_sublist _))))) hx))
  · have := v_end hpre
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- **`median3_rec`'s precondition** on `cur`, its three runs of `n / 8` words at `cur`'s words `0`,
`4 (n / 8)` and `7 (n / 8)`, the closure `e` in R8. -/
theorem median3_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {S' : Nat} (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ d.dmem) (hdf : d.df = false) (hkeep : Keeps σ S m0 d.dmem) {A cur B : List Nat}
    (h8 : 8 ≤ cur.length) (hv : UsizesAt d.dmem (reg m0 .rdi) (A ++ cur ++ B))
    (hperm : (A ++ cur ++ B).Perm xs)
    (hrdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length))
    (hrsi : reg d .rsi = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) +
      BitVec.ofNat 64 (8 * (4 * (cur.length / 8))))
    (hrdx : reg d .rdx = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) +
      BitVec.ofNat 64 (8 * (7 * (cur.length / 8))))
    (hrcx : reg d .rcx = BitVec.ofNat 64 (cur.length / 8)) (hr8 : reg d .r8 = e) :
    Median3Pre rt S' σ sizes cur (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) c sp d := by
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  obtain ⟨-, hrs, hpw⟩ := cur_rs hpre (by omega) hperm
  have hsub : [(reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * cur.length),
      (sp, 8 * sizes.length), (e, 8), (c, 16)].Sublist
      ((reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * cur.length) ::
        (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0) :=
    .cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  have hq : (BitVec.ofNat 64 (cur.length / 8)).toNat = cur.length / 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Median3Pre
  simp only [hrcx, hr8, hq]
  refine ⟨callee_rtPre hpre hS' hd hk hinv, (UsizesAt.split (UsizesAt.split hv).1).2,
    fun x hx => (cur_word hpre hperm hx).1, by omega, fun p hp => ?_, clos_of hpre hkeep,
    sizes_of hpre hkeep,
    callee_regions hpre hS' hd (fun x hx => hrs x (hsub.subset hx)) (hpw.sublist hsub), hdf⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by omega, by rw [hrdi, off]; simp⟩
  · exact ⟨4 * (cur.length / 8), by omega, by rw [hrsi, off]⟩
  · exact ⟨7 * (cur.length / 8), by omega, by rw [hrdx, off]⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
