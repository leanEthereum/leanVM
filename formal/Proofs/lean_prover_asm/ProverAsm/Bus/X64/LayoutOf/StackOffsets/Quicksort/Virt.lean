module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Small32
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Revar

/-!
# The small sort from the partition loop

The partition loop leaves at most `32` words `cur` at `v`'s word `|A|`, `v` holding `A ++ cur ++ B`
with `keySort xs = A ++ keySort cur ++ B` (`Sub`), and goes to the small sort. The small sort's
proof (`ss_done`) is for an entry state: `virt m0 v n d` is one, `m0` with `cur`'s address and
length in RDI and RSI, no limit, no ancestor, the memory `d` (`virt_pre`). The cut moves to it with
the ghosts of those registers changed (`At2.revar`), and its return is `m0`'s, with `v` sorted
(`done_virt`): `small_from_loop`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

/-- The entry state the small sort sees from the loop: `v` in RDI, `n` in RSI, no limit (R8), no
ancestor (R9), the memory `d`. -/
def virt (m0 : MachineData) (v n : BitVec 64) (d : DataMem) : MachineData :=
  { m0 with regs := (((m0.regs.set64 .rdi v).set64 .rsi n).set64 .r8 0).set64 .r9 0, dmem := d }

/-- The ghosts of RDI, RSI, R8 and R9 set for `virt`. -/
def vg (g : Nat → BitVec 64) (v n : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 5 then v else if j = 4 then n else if j = 8 then 0 else if j = 9 then 0 else g j

/-- The ghosts `vg` changes. -/
def vgP (j : Nat) : Bool := j == 4 || j == 5 || j == 8 || j == 9

/-- `v` holds `A ++ cur ++ B`, a permutation of `xs`; `cur`'s address and length at ghosts 22, 23;
sorting `cur` there sorts `xs`. -/
def Sub (m0 : MachineData) (sizes xs A cur B : List Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) ∧ g 23 = BitVec.ofNat 64 cur.length ∧
    UsizesAt d.dmem (reg m0 .rdi) (A ++ cur ++ B) ∧ (A ++ cur ++ B).Perm xs ∧
    keySort sizes xs = A ++ keySort sizes cur ++ B

/-- The small sort's facts from the loop. -/
def PSL [Kraken.Labels] (m0 : MachineData) (sizes xs A cur B : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 e c g ∧ Sub m0 sizes xs A cur B g d ∧ 0 < cur.length ∧ cur.length ≤ 32

theorem virt_rsp (m0 : MachineData) (v n : BitVec 64) (d : DataMem) :
    rspOf (virt m0 v n d) = rspOf m0 := rfl

theorem virt_saved {m0 : MachineData} {v n : BitVec 64} {d : DataMem} {r : Reg64}
    (h : calleeSaved r = true) : (virt m0 v n d).regs.get64 r = m0.regs.get64 r := by
  cases r <;> first | rfl | cases h

/-- `usize`s side by side, apart. -/
theorem UsizesAt.split {d : DataMem} {b : BitVec 64} {l r : List Nat} (h : UsizesAt d b (l ++ r)) :
    UsizesAt d b l ∧ UsizesAt d (b + BitVec.ofNat 64 (8 * l.length)) r := by
  obtain ⟨hnw, hw⟩ := h
  unfold NoWrap at hnw
  simp only [List.length_append] at hnw
  refine ⟨⟨by unfold NoWrap; omega, fun i hi => by
    have := hw i (by simp; omega)
    rwa [List.getElem_append_left hi] at this⟩, ⟨?_, fun i hi => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos r.length with h0 | h0
    · unfold NoWrap; rw [h0]; have := (b + BitVec.ofNat 64 (8 * l.length)).isLt; omega
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · have := hw (l.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    rw [off, addr_add, ← Nat.mul_add]
    simpa only [Nat.add_sub_cancel_left] using this

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- A range of `v`'s words. -/
theorem within_v (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {a m : Nat}
    (hm : 0 < m) (h : a + m ≤ xs.length) :
    Within (reg m0 .rdi + BitVec.ofNat 64 (8 * a), 8 * m) (reg m0 .rdi, 8 * xs.length) := by
  have hnw := (v_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  unfold NoWrap at hnw
  rw [hn] at hnw
  unfold Within
  simp only
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of a range of `v`'s words is `v`'s. -/
theorem vs_of_within (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {a m : Nat}
    (hm : 0 < m) (h : a + m ≤ xs.length) {b : BitVec 64}
    (hb : InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * a)) (8 * m) b) : VS m0 b := by
  have hnw := (v_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  unfold NoWrap at hnw
  rw [hn] at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hb
  refine .inl ?_
  rw [inRange_iff (by rw [hn]; omega), hn]
  omega

/-- **`cur`'s range, the scratch's and the function's own ranges**: each off the entry's stack, none
the runtime's, pairwise apart; the last ones the precondition's. -/
theorem cur_rs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A cur B : List Nat}
    (h0 : 0 < cur.length) (hperm : (A ++ cur ++ B).Perm xs) :
    (∀ x ∈ (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0,
      x ∈ rsAll sizes xs sp e c m0) ∧
    (∀ x ∈ (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * cur.length) ::
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0, RangeOk σ S m0 x) ∧
    ((reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * cur.length) ::
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0).Pairwise
      fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have wv := within_v hpre (a := A.length) (m := cur.length) h0 (by omega)
  have htail : ((reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0).Sublist
      ((reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: (rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9))) :=
    List.Sublist.cons_cons _ (List.sublist_append_left _ _)
  have hin : ∀ x ∈ (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0,
      x ∈ rsAll sizes xs sp e c m0 := fun x hx => List.mem_cons_of_mem _ (htail.subset hx)
  have hsub := List.pairwise_cons.mp hpw
  refine ⟨hin, fun x hx => ?_, List.pairwise_cons.mpr ⟨fun y hy => wv.apart ⟨le_rfl, le_rfl⟩
    (hsub.1 y (htail.subset hy)), hsub.2.sublist htail⟩⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact (hall _ (List.mem_cons_self ..)).sub wv
  · exact hall x (hin x hx)

/-- **The GOT slot**, apart from `cur`'s range and the precondition's other ranges `rs`, off a stack
of `S'` bytes below `d`'s RSP. -/
theorem got_cur (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A cur B : List Nat}
    (h0 : 0 < cur.length) (hperm : (A ++ cur ++ B).Perm xs) {d : MachineData}
    (hkeep : Keeps σ S m0 d.dmem) {S' : Nat}
    (hst : Apart (gotAddr "memcpy") 8 (rspOf d - BitVec.ofNat 64 S') (S' + 8))
    {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ x ∈ rs, x = (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * cur.length) ∨
      x ∈ rsAll sizes xs sp e c m0) : GotOwn σ S' rs sortGot d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hgot, hgown⟩, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have wv := within_v hpre (a := A.length) (m := cur.length) h0 (by omega)
  refine ⟨GotAt.transport hgot (fun l hl i hi => ?_) (fun l hl => ?_) (fun l hl a ha => ?_), hgown⟩
  · obtain rfl : l = "memcpy" := by simpa [sortGot] using hl
    exact hkeep _ (got_mine hpre hi)
  · obtain rfl : l = "memcpy" := by simpa [sortGot] using hl
    exact hst
  · rcases hrs a ha with rfl | ha
    · exact Within.apart (x := (gotAddr l, 8)) (y := (gotAddr l, 8)) ⟨le_rfl, le_rfl⟩ wv
        ((hgot.1 l hl).2.2.2 _ (List.mem_cons_self ..))
    · exact (hgot.1 l hl).2.2.2 a ha

/-- **The entry state the small sort sees from the loop.** -/
theorem virt_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {d : DataMem}
    (hk : Kept m0.dmem d) (hinv : rt.Inv σ d) (hkeep : Keeps σ S m0 d) {A cur B : List Nat}
    (h0 : 0 < cur.length) (hv : UsizesAt d (reg m0 .rdi) (A ++ cur ++ B))
    (hperm : (A ++ cur ++ B).Perm xs) :
    QuicksortPre rt S σ 0 sizes cur e c sp
      (virt m0 (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) (BitVec.ofNat 64 cur.length) d) := by
  obtain ⟨hrt, -, hn, hlt, hnd, hms, hk48, h48, -, -, -, -, -, ⟨hgot, -⟩, hdf⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hcur : ∀ x ∈ cur, x ∈ xs := fun x hx => hperm.mem_iff.mp (by simp [hx])
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have hn64 : cur.length < 2 ^ 64 := by omega
  set m' := virt m0 (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) (BitVec.ofNat 64 cur.length) d
  obtain ⟨hin, hrs, hpw'⟩ := cur_rs hpre h0 hperm
  have hanc : ancRegion (0 : BitVec 64) = [] := by simp [ancRegion]
  have hreg : Regions σ m' S ((reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * cur.length) ::
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0 ++ ancRegion (0 : BitVec 64)) := by
    rw [hanc, List.append_nil]
    exact ⟨hrs, hpw'⟩
  have hgot' : GotOwn σ S ((reg m0 .rdi + BitVec.ofNat 64 (8 * A.length), 8 * cur.length) ::
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rsMine sizes sp e c m0 ++ ancRegion (0 : BitVec 64))
      sortGot m' := by
    rw [hanc, List.append_nil]
    exact got_cur hpre h0 hperm (d := m') hkeep (hgot.1 "memcpy" (by simp [sortGot])).2.2.1
      fun x hx => (List.mem_cons.mp hx).imp (fun h => h) (hin x)
  refine ⟨⟨⟨hrt.1.1, hrt.1.2.1, fun i hi => hk _ (hrt.1.2.2 i hi)⟩, hinv, hrt.2.2.1, hrt.2.2.2⟩,
    (UsizesAt.split (UsizesAt.split hv).1).2, ?_, fun x hx => hlt x (hcur x hx), ?_,
    fun i hi => hk _ (hms i hi), by show cur.length ≤ (reg m0 .rcx).toNat; omega, h48,
    by show (0 : BitVec 64).toNat % 2 ^ 32 ≤ 0; rfl, stackArg_of hpre hkeep, clos_of hpre hkeep,
    .inl rfl, hreg, hgot', hdf, ?_⟩
  · show (BitVec.ofNat 64 cur.length).toNat = cur.length
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  · have := (hperm.nodup_iff.mpr hnd)
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
  · show (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)).toNat + 8 * cur.length < 2 ^ 64
    have := v_end hpre
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- The return address's bytes at a cut: as at the entry. -/
theorem ret_kept (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) B P g st) (hc : FrameCut B) {i : Nat} (hi : i < 8) :
    st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have ht : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  refine hA.frame _ fun h => ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
  · obtain rfl := hc.2 q hq
    have := (dirty_frame hA hc ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩).2
    omega
  · exact frame_not_out hpre hS (by omega) (by omega) (.inr (.inr h))
  · exact frame_not_out hpre hS (by omega) (by omega) h
  · have := (frame_ok hpre hS (a := rspOf m0 + BitVec.ofNat 64 i) (by omega) (by omega)).2.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **The small sort's return is the function's**, `v` sorted: the bytes the loop changed are the
frame's and `v`'s or the scratch's; the small sort's, `cur`'s, the scratch's or its stack's. -/
theorem done_virt (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st2 : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) B P g st) (hc : FrameCut B) {A cur B' : List Nat}
    (h0 : 0 < cur.length)
    (hv : UsizesAt st.data.dmem (reg m0 .rdi) (A ++ cur ++ B')) (hperm : (A ++ cur ++ B').Perm xs)
    (hks : keySort sizes xs = A ++ keySort sizes cur ++ B')
    (h : Done rt S σ sizes cur
      (virt m0 (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) (BitVec.ofNat 64 cur.length)
        st.data.dmem) st2) : Done rt S σ sizes xs m0 st2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  set m' := virt m0 (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) (BitVec.ofNat 64 cur.length)
    st.data.dmem
  have hlen : (A ++ cur ++ B').length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have hret : retOf m' = retOf m0 := by
    rw [retOf_eq_word, retOf_eq_word]
    unfold word
    rw [show rspOf m' = rspOf m0 from rfl, show m'.dmem = st.data.dmem from rfl,
      loadInt_congr (fun i hi => ret_kept hpre hS hA hc hi)]
  rcases h with ⟨hpc, hrsp, ⟨⟨hsv, hinv, hla, hso, hown⟩, hsort, hdf⟩⟩ | h
  · refine .inl ⟨hpc.trans hret, hrsp, ⟨⟨⟨fun r hr => (hsv.1 r hr).trans (virt_saved hr),
      hA.kept.trans hsv.2⟩, hinv, hla, ?_, fun p hp => .inl hp⟩, ?_, hdf⟩⟩
    · intro a ha
      have hcur : ¬InRange (reg m' .rdi) (8 * cur.length) a := fun h' =>
        ha (.inr (.inr (.inl (.inl (by
          have := vs_of_within hpre (a := A.length) (m := cur.length) h0 (by omega) h'
          rcases this with h | h
          · rwa [hn] at h
          · exact absurd h (fun h2 => ha (.inr (.inr (.inl (.inr h2))))))))))
      rw [hso a fun h' => by
        rcases h' with h' | h' | h' | h'
        · exact ha (.inl h')
        · exact ha (.inr (.inl h'))
        · rcases h' with h' | h'
          · exact hcur h'
          · exact ha (.inr (.inr (.inl (.inr h'))))
        · refine ha (.inr (.inr (.inr ?_)))
          cases h0 : m0.dmem.get? a with
          | none => rfl
          | some _ =>
            have := hA.kept a (by rw [h0]; rfl)
            change (st.data.dmem.get? a).isNone = true at h'
            rw [Option.isNone_iff_eq_none.mp h'] at this
            cases this]
      refine hA.frame a fun h' => ?_
      rcases h' with ⟨q, hq, rest⟩ | h' | h' | h'
      · obtain rfl := hc.2 q hq
        have hf := dirty_frame hA hc ⟨_, List.mem_singleton_self _, rest⟩
        refine ha (.inr (.inl ?_))
        unfold scratch
        rw [inRange_iff (by rw [Coarsen.rsp_sub hS0]; omega), Coarsen.rsp_sub hS0]
        have := hf.1; have := hf.2; omega
      · rcases h' with h' | h'
        · exact ha (.inr (.inr (.inl (.inl (by rwa [hn] at h')))))
        · exact ha (.inr (.inr (.inl (.inr h'))))
      · rcases h' with h' | h' | h'
        · exact ha (.inl h')
        · refine ha (.inr (.inl ?_))
          unfold scratch
          rw [inRange_iff (by rw [Coarsen.rsp_sub hS0]; omega)] at h' ⊢
          omega
        · rcases h' with h' | h'
          · exact ha (.inr (.inr (.inl (.inl (by rwa [hn] at h')))))
          · exact ha (.inr (.inr (.inl (.inr h'))))
      · exact ha (.inr (.inr (.inr h')))
    · -- `A`, `B'` as they were, `cur` sorted
      have hkept : ∀ i, i < 8 * xs.length →
          ¬InRange (reg m' .rdi) (8 * cur.length) (reg m0 .rdi + BitVec.ofNat 64 i) →
          st2.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
            st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi hni =>
        hso _ fun h' => by
          have hvs : VS m0 (reg m0 .rdi + BitVec.ofNat 64 i) := v_vs hpre hi
          rcases h' with h' | h' | h' | h'
          · exact (VS.ok hpre hvs).1 h'
          · exact (VS.ok hpre hvs).2.1 (by
              unfold scratch at h'; unfold scratchRet
              rw [show rspOf m' = rspOf m0 from rfl] at h'
              rw [inRange_iff (by rw [Coarsen.rsp_sub hS0]; omega)] at h' ⊢
              omega)
          · rcases h' with h' | h'
            · exact hni h'
            · exact v_not_piece hpre (o' := 0) (m' := (reg m0 .rcx).toNat) (by
                obtain ⟨-, -, -, -, -, -, hk, h48, -⟩ := pre_parts hpre; omega) (by simp)
                (show i < 8 * xs.length from hi) (by
                  rw [show 8 * 0 = 0 from rfl, BitVec.add_zero]; exact h')
          · have := hA.kept _ (VS.mapped hpre hvs)
            change (st.data.dmem.get? _).isNone = true at h'
            rw [Option.isNone_iff_eq_none.mp h'] at this
            cases this
      obtain ⟨hvA, hvB⟩ := UsizesAt.split (hv)
      obtain ⟨hvA', -⟩ := UsizesAt.split hvA
      have hA2 : UsizesAt st2.data.dmem (reg m0 .rdi) A :=
        StackOffsets.UsizesAt.of_eq hvA' fun i hi => hkept i (by omega) fun h' => by
          rw [show reg m' .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) from rfl,
            inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h'
          omega
      have hB2 : UsizesAt st2.data.dmem
          (reg m0 .rdi + BitVec.ofNat 64 (8 * (A ++ cur).length)) B' :=
        StackOffsets.UsizesAt.of_eq hvB fun i hi => by
          rw [addr_add]
          refine hkept _ (by simp only [List.length_append]; omega) fun h' => ?_
          rw [show reg m' .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) from rfl,
            inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by simp only [List.length_append]; omega)] at h'
          simp only [List.length_append] at h'
          omega
      have hlk : (keySort sizes cur).length = cur.length := (keySort_perm sizes cur).length_eq
      show UsizesAt st2.data.dmem (reg m0 .rdi) (keySort sizes xs)
      rw [hks]
      refine UsizesAt.append (UsizesAt.append hA2 hsort (by
        unfold NoWrap; simp only [List.length_append, hlk]; omega)) ?_ (by
        unfold NoWrap; simp only [List.length_append, hlk]; omega)
      simpa only [List.length_append, hlk] using hB2
  · exact .inr h

/-- **The small sort from the partition loop**: `v` holds `A ++ cur ++ B`, at most `32` words
`cur` at the small sort's head. -/
theorem small_from_loop (hp : Placed code k) (hS : 200 ≤ S) (h4 : Sort4Spec rt (S - 128))
    (hmg : MergeSpec rt (S - 128)) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ss (Pq rt σ S m0 ss (PSL m0 sizes xs A cur B e c)) g st) :
    Ends rt S σ sizes xs m0 st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨hdf, hinv, -, -, hclo, ⟨e22, e23, hv, hperm, hks⟩, h0, hN⟩ := hA.p
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hkeep := keeps_at hpre hS128 hA frameCut_ss
  set v := reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)
  set n := BitVec.ofNat 64 cur.length
  set m' := virt m0 v n st.data.dmem
  have hpre' := virt_pre hpre hA.kept hinv hkeep h0 hv hperm
  set g' := vg g v n
  have e17 := base17 hA
  have hclo' : Clo m' e c g' := hclo
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre' (B := ss) (g := g') rfl (by decide) rfl e17 hclo'
  have hA' : At2 k m' 128 (Out σ S m') (Hv m') ss (Pq rt σ S m' ss (PS m' cur e c)) g' st := by
    refine At2.revar (p := vgP) hA ⟨fun r => ?_, ?_, hA.fixed.base⟩ (fun q hq => ?_) (fun j hj => ?_)
      (by decide) rfl rfl (fun a h => ?_) ⟨hdf, hinv, hreg, hba, hclo', e22, e23, hN, ?_⟩
    · cases r <;> first | rfl | exact hA.fixed.regs _
    · show g 16 = word st.data.dmem (rspOf m0)
      rw [hA.fixed.ret]
      unfold word
      rw [loadInt_congr (fun i hi => ret_kept hpre hS128 hA frameCut_ss hi)]
    · simp only [ss, rs0, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [vgP, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hj
      simp [g', vg, hj.1.1.1, hj.1.1.2, hj.1.2, hj.2]
    · rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr ?_)
        rcases h with h | h
        · have hnwv := (v_region hpre).1.1
          unfold NoWrap at hnwv
          rw [hn] at hnwv
          refine vs_of_within hpre (a := A.length) (m := cur.length) h0 (by omega) ?_
          have : (reg m' .rsi).toNat = cur.length := by
            show (BitVec.ofNat 64 cur.length).toNat = _
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rwa [this] at h
        · exact .inr h
    · exact (UsizesAt.split (UsizesAt.split hv).1).2
  exact Eventually.mono (ss_done hp hS h4 hmg hpre' hA') fun st2 h =>
    done_virt hpre hS128 hA frameCut_ss h0 hv hperm hks h

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
