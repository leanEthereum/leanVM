module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Small
import Elf.X64.Sym.Cfg.RtPost

/-!
# `stack_offsets`: the call of `insertion_sort_shift_left`

`si_step`: below 21 sizes, `insertion_sort_shift_left` by its contract (`InsertionSpec`): the order's
buffer, filled with `0..n`, becomes the model's order (`sorted_eq_order`). `driftsort_main`'s call,
from 21 sizes, is `Drift`'s.

A callee entered 80 bytes below the entry's RSP sees three kinds of bytes, pairwise apart and each
apart from its stack (`apart_of_disj`): the frame above its return slot (`FrHi`), the bytes the
function only reads (`Mine`), and the order's buffer.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wSi := run code (jumpTable code) cuts si.i si.S

/-- Two ranges whose bytes have disjoint properties are apart. -/
theorem apart_of_disj {P Q : BitVec 64 → Prop} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hn2 : 0 < n2) (h1 : ∀ i < n, P (b + BitVec.ofNat 64 i)) (h2 : ∀ i < n2, Q (b2 + BitVec.ofNat 64 i))
    (hd : ∀ a, P a → Q a → False) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1', h2'⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1' h2'
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact hd _ (h1 i hi) (hj' ▸ h2 j hj)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData}

/-- A byte of the frame above a callee's return slot. -/
def FrHi (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - 72 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8

/-- A byte of the order's buffer, a block the function allocated. -/
def InBuf (σ0 : RtState) (m0 : MachineData) (σ : RtState) (a : BitVec 64) : Prop :=
  (σ0.own a ∨ Unm m0 a) ∧ ¬σ.own a

/-- The three kinds of bytes a callee sees. -/
def Kind (σ0 : RtState) (S : Nat) (m0 : MachineData) (σ : RtState) (a : BitVec 64) : Nat → Prop
  | 0 => FrHi m0 a
  | 1 => Mine σ0 S m0 a
  | _ => InBuf σ0 m0 σ a

/-- **Bytes of different kinds differ.** -/
theorem kind_disj (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) {σ : RtState}
    {p q : Nat} (hpq : p ≠ q) (hp : p < 3) (hq : q < 3) (a : BitVec 64)
    (h1 : Kind σ0 S m0 σ a p) (h2 : Kind σ0 S m0 σ a q) : False := by
  have fr_mine : FrHi m0 a → Mine σ0 S m0 a → False := fun hf hm =>
    hm.2.2 (frame_stack hpre hS (by unfold FrHi at hf; omega) hf.2)
  have fr_buf : FrHi m0 a → InBuf σ0 m0 σ a → False := fun hf hb => by
    obtain ⟨hm, ho, -⟩ := frame_ok hpre hS (by unfold FrHi at hf; omega) hf.2
    rcases hb.1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  have mine_buf : Mine σ0 S m0 a → InBuf σ0 m0 σ a → False := fun hm hb => by
    rcases hb.1 with h | h
    · exact hm.2.1 h
    · exact hm.not_unm h
  match p, q, hp, hq with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ => exact absurd rfl hpq
  | 0, 1, _, _ => exact fr_mine h1 h2
  | 1, 0, _, _ => exact fr_mine h2 h1
  | 0, 2, _, _ => exact fr_buf h1 h2
  | 2, 0, _, _ => exact fr_buf h2 h1
  | 1, 2, _, _ => exact mine_buf h1 h2
  | 2, 1, _, _ => exact mine_buf h2 h1

/-- **A callee's regions**: of one kind each, apart from its stack, none the runtime's. -/
theorem kind_offStack (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) (hSr : Sr + 80 ≤ S)
    {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {b : BitVec 64} {n p : Nat} (hp : p < 3)
    (hn : 0 < n) (hnw : NoWrap b n) (hk : ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) p) :
    OffStack d Sr b n ∧ ∀ i < n, ¬σ.own (off b i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  refine ⟨⟨hnw, ?_⟩, fun i hi ho => ?_⟩
  · have hsr : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 80 - Sr := by
      rw [hrsp, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [h80]; omega), h80]
    refine apart_of_disj (P := fun a => Kind σ0 S m0 σ a p) (Q := fun a => scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 72) hn
      (by omega) hk (fun i hi => ?_) fun a h1 h2 => ?_
    · have ht : (rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - 80 - Sr + i := by rw [toNat_add_ofNat _ _ (by omega), hsr]
      refine ⟨?_, by rw [ht]; omega⟩
      unfold scratchRet
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0, ht]
      omega
    · match p, hp, h1 with
      | 0, _, h => have h : FrHi m0 a := h; unfold FrHi at h; omega
      | 1, _, h => have h : Mine σ0 S m0 a := h; exact h.2.2 h2.1
      | 2, _, h =>
        have h : InBuf σ0 m0 σ a := h
        obtain ⟨hm, ho⟩ := stack_ok hpre h2.1
        rcases h.1 with h | h
        · exact ho h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · match p, hp, hk i hi with
    | 0, _, h =>
      have h : FrHi m0 _ := h
      exact frame_not_own hpre hS hrt (by unfold FrHi at h; omega) h.2 ho
    | 1, _, h => have h : Mine σ0 S m0 _ := h; exact mine_not_own hrt h ho
    | 2, _, h => have h : InBuf σ0 m0 σ _ := h; exact h.2 ho


omit [Host] in
/-- A byte of a range is its base plus an index. -/
theorem inRange_elim {b a : BitVec 64} {n : Nat} (h : InRange b n a) :
    ∃ i < n, a = b + BitVec.ofNat 64 i :=
  ⟨(a - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- **A range of frame or buffer bytes holds no byte of the runtime's GOT slots.** -/
theorem kind_gotApart (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) {σ : RtState}
    {b : BitVec 64} {n p : Nat} (hp : p < 3) (hp1 : p ≠ 1)
    (hk : ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) p) : GotApart b n := by
  intro l hl i hi hin
  obtain ⟨j, hj, he⟩ := inRange_elim hin
  have hgs := (pre_rt hpre).2.2.2.2.1.1 l hl
  match p, hp, hp1, hk j hj with
  | 0, _, _, h =>
    have h : FrHi m0 _ := h
    rw [← he] at h
    exact (pre_rt hpre).2.2.2.2.2 l hl i hi (frame_stack hpre hS (by unfold FrHi at h; omega) h.2)
  | 1, _, hp1, _ => exact hp1 rfl
  | 2, _, _, h =>
    have h : InBuf σ0 m0 σ _ := h
    rw [← he] at h
    rcases h.1 with h' | h'
    · exact hgs.2.2 i hi h'
    · have hm := hgs.1.1 i hi
      unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

/-- **A callee's regions**: three of kinds `p`, `q`, `r`, pairwise different, off its stack,
none the runtime's, pairwise apart. -/
theorem kind_regions (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) (hSr : Sr + 80 ≤ S)
    {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {rs : List (BitVec 64 × Nat)}
    (hk : ∀ x ∈ rs, 0 < x.2 ∧ NoWrap x.1 x.2 ∧ ∃ p < 3,
      (∀ i < x.2, Kind σ0 S m0 σ (x.1 + BitVec.ofNat 64 i) p) ∧ (p = 1 → GotApart x.1 x.2))
    (hpw : rs.Pairwise fun x y => 0 < x.2 ∧ 0 < y.2 ∧ ∃ p < 3, ∃ q < 3, p ≠ q ∧
      (∀ i < x.2, Kind σ0 S m0 σ (x.1 + BitVec.ofNat 64 i) p) ∧
      ∀ i < y.2, Kind σ0 S m0 σ (y.1 + BitVec.ofNat 64 i) q) :
    Regions σ d Sr rs := by
  refine ⟨fun x hx => ?_, hpw.imp fun {x y} ⟨hx, hy, p, hp, q, hq, hpq, h1, h2⟩ =>
    apart_of_disj hx hy h1 h2 (kind_disj hpre hS hpq hp hq)⟩
  obtain ⟨hn, hnw, p, hp, h, hg⟩ := hk x hx
  obtain ⟨h1, h2⟩ := kind_offStack hpre hS hSr hrt hrsp hp hn hnw h
  refine ⟨h1, h2, ?_⟩
  by_cases hp1 : p = 1
  · exact hg hp1
  · exact kind_gotApart hpre hS hp hp1 h


/-- **The call of `insertion_sort_shift_left`**: the order's buffer becomes the model's order, at
`ri`; or the sort stops. -/
theorem si_step {Stp : MachineState → Prop} (hp : Placed code k) (hins : InsertionS Stp rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : StackOffsetsPre rt S σ0 sizes m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) si (PS true rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) ri (PR rt σ0 m0 sizes) g' st' (rtRel σ0.own)) ∨ Stp st') st := by
  have hS : 80 ≤ S := by omega
  obtain ⟨hdf, h27, -, hnpos, σ1, hbuf, hF⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hn8 := len8 hpre
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  have h3 : (g 3).toNat = sizes.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have h17 := base17 hA
  have hb0 : (si.envAt k g st.data).regions[0]? = some (g 17, 88) := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSi ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data :=
    rtAt_leaf (lim := [(0, 0, 80)]) hpre hS hA rfl hm (by decide +kernel) (by decide +kernel) hbuf.1
  have hnb1 : NewBlk σ0 m0 σ1 st1.data (g 26) (8 * sizes.length) := hbuf.2.2.1.kept hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (si.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, h17]
    exact BitVec.add_zero _
  -- a byte outside the frame is kept by the leaf
  have hkeep : ∀ a, ¬FrHi m0 a → ¬((rspOf m0).toNat - 80 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 72) →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 => hso a fun ha => by
    obtain ⟨q1, q2⟩ := inLim_frame hpre hS hA rfl (lim := [(0, 0, 80)]) (by decide) ha
    unfold FrHi at h1
    omega
  -- the buffer's bytes
  have hbufb : ∀ i < 8 * sizes.length, InBuf σ0 m0 σ1 (g 26 + BitVec.ofNat 64 i) := fun i hi =>
    ⟨(hnb1.2.2 i hi).1, (hnb1.2.2 i hi).2⟩
  have hbufk : ∀ i < 8 * sizes.length,
      st1.data.dmem.get? (g 26 + BitVec.ofNat 64 i) = st.data.dmem.get? (g 26 + BitVec.ofNat 64 i) :=
    fun i hi => hkeep _ (fun h => kind_disj hpre hS (p := 0) (q := 2) (by decide) (by decide)
      (by decide) _ h (hbufb i hi)) (fun h => by
        obtain ⟨hm', ho, -⟩ := frame_ok hpre hS h.1 (by omega)
        rcases (hbufb i hi).1 with h' | h'
        · exact ho h'
        · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm')
  have hFr : UsizesAt st1.data.dmem (g 26) (List.range sizes.length) := by
    refine ⟨by have := hnb1.2.1; simpa using this, fun i hi => ?_⟩
    simp only [List.length_range] at hi
    rw [List.getElem_range]
    refine ProverAsm.Bus.X64.UsizeAt.of_eq (hF i hi) fun t ht => ?_
    rw [addr_add]; exact hbufk _ (by omega)
  -- `sizes`, read only
  have hsz : UsizesAt st1.data.dmem (reg m0 .rsi) sizes := by
    refine UsizesAt.of_eq (pre_parts hpre).2.2.1 fun i hi => ?_
    have hmine := sizes_mine hpre hi
    rw [← mine_kept hpre hS hA (by decide +kernel) hmine]
    refine hkeep _ (fun h => kind_disj hpre hS (σ := σ1) (p := 0) (q := 1) (by decide) (by decide) (by decide) _ h
      hmine) fun h => hmine.2.2 (frame_stack hpre hS h.1 (by omega))
  -- the closure: `sizes`' pointer and length in the locals
  have hw8 := Coarsen.usize_known (off := 8) (v := .var 4) hA.m hm hb0 (by decide) (by decide)
    (by decide +kernel)
  have hw16 := Coarsen.usize_known (off := 16) (v := .var 3) hA.m hm hb0 (by decide) (by decide)
    (by decide +kernel)
  have e8 : g 17 + BitVec.ofNat 64 8 = rspOf m0 - BitVec.ofNat 64 72 := by
    rw [h17]; apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h80]; omega), h80, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega
  have hrdx : reg st1.data .rdx = g 17 + BitVec.ofNat 64 8 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.ptr 0 8) rfl]
    show (si.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]; rfl
  have hrdi : reg st1.data .rdi = g 26 := hm.regs .rdi (.var 26) rfl
  have hrsi : (reg st1.data .rsi).toNat = sizes.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.var 3) rfl]; exact h3
  have hclos : SizesRefAt st1.data.dmem (reg st1.data .rdx) (reg m0 .rsi) sizes := by
    refine ⟨?_, ?_, hsz⟩
    · rw [hrdx, ← h4]; exact hw8
    · rw [hrdx, off, addr_add, ← h3]; exact hw16
  -- the closure's 16 bytes are the frame's, above the callee's return slot
  have hcl : ∀ i < 16, FrHi m0 (reg st1.data .rdx + BitVec.ofNat 64 i) := fun i hi => by
    rw [hrdx, e8]
    unfold FrHi
    rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
    omega
  have hmine : ∀ i < 8 * sizes.length, Kind σ0 S m0 σ1 (reg m0 .rsi + BitVec.ofNat 64 i) 1 :=
    fun i hi => sizes_mine hpre hi
  have hbk : ∀ i < 8 * sizes.length, Kind σ0 S m0 σ1 (reg st1.data .rdi + BitVec.ofNat 64 i) 2 :=
    fun i hi => by rw [hrdi]; exact hbufb i hi
  have hnwS : NoWrap (reg m0 .rsi) (8 * sizes.length) := (pre_parts hpre).2.2.1.1
  have hnwB : NoWrap (reg st1.data .rdi) (8 * sizes.length) := by rw [hrdi]; exact hnb1.2.1
  have hnwC : NoWrap (reg st1.data .rdx) 16 := by
    unfold NoWrap; rw [hrdx, e8, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega
  have hreg : Regions σ1 st1.data Sr [(reg st1.data .rdi, 8 * sizes.length),
      (reg m0 .rsi, 8 * sizes.length), (reg st1.data .rdx, 16)] := by
    refine kind_regions hpre hS hSr hrt1 hrsp (fun x hx => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨by omega, hnwB, 2, by decide, hbk, by intro h; cases h⟩
      · exact ⟨by omega, hnwS, 1, by decide, hmine, fun _ =>
          ((pre_parts hpre).2.2.2.2.2.2.2.1.1 (reg m0 .rsi, 8 * sizes.length) (by simp)).2.2⟩
      · exact ⟨Nat.lt_of_sub_eq_succ rfl, hnwC, 0, by decide, hcl, by intro h; cases h⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨⟨by omega, by omega, 2, by decide, 1, by decide, by decide, hbk, hmine⟩,
        ⟨by omega, Nat.lt_of_sub_eq_succ rfl, 2, by decide, 0, by decide, by decide, hbk, hcl⟩⟩,
        ⟨by omega, Nat.lt_of_sub_eq_succ rfl, 1, by decide, 0, by decide, by decide, hmine, hcl⟩⟩
  have hPc : SortPre rt Sr σ1 (fun d e ↦ SizesRefAt d e (reg m0 .rsi) sizes) 16 sizes
      (List.range sizes.length) (reg m0 .rsi) st1.data := by
    refine ⟨callee_rtPre hpre hSr hrsp hk0 hrt1, by rw [hrdi]; exact hFr, by simpa using hrsi,
      fun x hx => List.mem_range.mp hx, hclos, hsz, by simpa using hreg,
      (Coarsen.df_leaf hm).trans hdf⟩
  refine Eventually.mono (At2.callS (Stp := Stp) hA hm hpc
    (hins σ1 sizes (List.range sizes.length) (reg m0 .rsi)) ⟨hPc, by rw [List.length_range]; omega⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 10) (lim := [(0, 0, 80)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨
      InRange (reg st1.data .rdi) (8 * (List.range sizes.length).length) a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 ⟨σ2, ys, hpost, hnown, hlive, hys, hperm, hsorted, hdf2⟩
  simp only [List.length_range] at hpost hnown ⊢
  have hbufG : ∀ a, InRange (reg st1.data .rdi) (8 * sizes.length) a → σ0.own a ∨ Unm m0 a :=
    fun a h => by
      obtain ⟨i, hi, rfl⟩ := inRange_elim h
      rw [hrdi]; exact (hbufb i hi).1
  refine ⟨CallEff.of_rt hpost hk0 hrt1.2.2 (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) (fun a h => (hbufG a h).imp Or.inl id)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
      (call_apart hpre hS hSr hA (fun r hr => by interval_cases r <;> rfl) rfl (by decide)
        hrt1 hrsp (fun b n hb => by cases hb) (fun r b n hb i hi hG => ?_)),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)),
    hdf2, h27, by omega, σ2,
    ⟨⟨hpost.2.1, ⟨hpost.2.2.1, hrt1.call hpost⟩, fun a h => ?_⟩, ?_, ?_, hbuf.2.2.2⟩, ?_⟩
  · -- the regions are not the buffer
    obtain ⟨hn0, hok⟩ := std_ok hpre hS (std_mem hA (fun r hr => by interval_cases r <;> rfl) rfl
      (regions_lt (B := si.toCut) hb) hb)
    obtain ⟨j, hj, he⟩ := inRange_elim hG
    rw [hrdi] at he
    obtain ⟨hm', ho⟩ := hok i hi
    rw [he] at hm' ho
    rcases (hbufb j hj).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
  · rcases hpost.2.2.2.2.1 a h with h | h | h
    · exact hrt1.2.2 a h
    · exact hk0.isNoneRt h
    · exact hbufG a h
  · rw [hlive]; exact hbuf.2.1
  · refine ⟨fun i hi => hpost.keep.getRt (hnb1.2.2 i hi).2 (hnb1.1 i hi), hnb1.2.1, fun i hi => ⟨(hnb1.2.2 i hi).1, ?_⟩⟩
    refine hnown _ ?_
    rw [hrdi]
    unfold InRange
    show (g 26 + BitVec.ofNat 64 i - g 26).toNat < _
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · show UsizesAt st2.data.dmem (g 26) (offsetsOrder sizes)
    rw [← sorted_eq_order sizes hperm hsorted, ← hrdi]; exact hys

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
