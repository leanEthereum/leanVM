module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Env
import ProverAsm.Heavy

/-!
# `layout_of` from directive 305 on: read-only ranges at a cut

`AtO.recut`: the state at a cut with no open range, described with more read-only regions after the fixed ones, and with
other registers, words, bounds and aliases that hold there. The code reads some tables of the program at a place that
is no label: the slot 32 of a table's vtable, and the columns that `count_columns` returns.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks inRegions_one inRegions_nil inRegions_append apart_no_byte)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- The cut `A` with the read-only regions `ex` after its own, and other registers, words, bounds and aliases. -/
def plusC (A : Cut2) (ex : List (Nat × Nat)) (ret : Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (bd : List (Sym × Nat)) (al : List (Sym × Nat × Int)) : Cut2 :=
  { A with
    rs := A.rs ++ ex, regs := regs, vregs := [], words := ws, bounds := bd, aliases := al, ret := ret
    ro := A.ro ++ List.range' A.rs.length ex.length }

/-- What the change asks of the old cut with `nb` regions, all of them fixed. -/
def plusOk (A : Cut2) (nb : Nat) (ex : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (bd : List (Sym × Nat)) (al : List (Sym × Nat × Int)) : Bool :=
  decide (A.rs.length = nb) && decide (A.rs.take 2 = [(17, 920), (5, 208)]) && decide (A.born = []) &&
    decide ((0, 0, 912) ∈ A.dirty) && decide ((1, 0, 208) ∈ A.dirty) && decide (2 ≤ nb) &&
    (List.range nb).all (fun r ↦ decide (r < 2) || decide (r ∈ A.ro)) && ex.all (fun q ↦ decide (0 < q.2)) &&
    A.rs.all (fun q ↦ decide (0 < q.2)) && A.labels.all (fun q ↦ decide (q.2 < nb) && decide
        (A.labels.lookup q.1 = some q.2)) &&
    rsOk 912 (nb + ex.length) (plusC A ex 0 regs ws bd al)

/-- A value that reads only the ghosts and the fixed regions. -/
def lowSym (nb : Nat) : Sym → Bool
  | .var _ => true
  | .lit _ => true
  | .ptr r _ => decide (r < nb)
  | .label _ => true
  | _ => false

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k nb ret : Nat} {σ0 : RtState} {m0 : MachineData}
  {A : Cut2} {ex : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {ws : List Write} {bd : List (Sym × Nat)}
  {al : List (Sym × Nat × Int)} {bA : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

theorem plus_base {r : Nat} (hr : r < A.rs.length) : ((plusC A ex ret regs ws bd al).envAt k g st.data).base r =
    (A.envAt k g st.data).base r := by
  show ((((plusC A ex ret regs ws bd al).regions g)[r]?).map (·.1)).getD 0 = (((A.regions g)[r]?).map (·.1)).getD 0
  rw [Cut.regions_get, Cut.regions_get]
  show ((((A.rs ++ ex)[r]?).map _).map _).getD 0 = _
  rw [List.getElem?_append_left hr]

theorem plus_eval {v : Sym} (hv : lowSym A.rs.length v = true) :
    v.eval ((plusC A ex ret regs ws bd al).envAt k g st.data) = v.eval (A.envAt k g st.data) := by
  cases v with
  | var j => rfl
  | ptr r o => exact congrArg (· + BitVec.ofInt 64 o) (plus_base (of_decide_eq_true hv))
  | lit n => rfl
  | label l => rfl
  | _ => exact absurd hv Bool.false_ne_true

/-- **The state with more read-only regions.** -/
theorem TailEnv.recut (e : TailEnv Stp rt S Sc σ0 m0 k) (hA : AtO (lz rt S σ0 m0) k nb [1] A bA P g st)
    (h0 : blks nb A g = []) (hck : plusOk A nb ex regs ws bd al = true)
    (hex : ∀ q ∈ ex, NoWrap (g q.1) q.2 ∧ ∀ a, InRange (g q.1) q.2 a → ¬ (lz rt S σ0 m0).Src a ∧
      ¬ scratchRet m0 S a ∧ ¬ InRange (reg m0 .rdi) 208 a)
    (hr : ∀ q ∈ regs, reg st.data q.1 = q.2.eval ((plusC A ex ret regs ws bd al).envAt k g st.data))
    (hw : ∀ w ∈ ws, (w ∈ A.words ∧ w.r < nb ∧ lowSym nb w.v = true) ∨ w.n = 8 ∧ UsizeAt st.data.dmem
      (off (((plusC A ex ret regs ws bd al).envAt k g st.data).base w.r) w.off)
      (w.v.eval ((plusC A ex ret regs ws bd al).envAt k g st.data)).toNat)
    (hb : ∀ q ∈ bd, (q.1.eval ((plusC A ex ret regs ws bd al).envAt k g st.data)).toNat < q.2)
    (ha : ∀ q ∈ al, q.1.eval ((plusC A ex ret regs ws bd al).envAt k g st.data) =
      ((plusC A ex ret regs ws bd al).envAt k g st.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtO (lz rt S σ0 m0) k (nb + ex.length) [1] (plusC A ex ret regs ws bd al) bA P g st := by
  simp only [plusOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩ := hck
  subst k1
  set B := plusC A ex ret regs ws bd al with hB
  obtain ⟨hwr, σ, H⟩ := hA.p
  rw [h0] at H
  have hrB : rsOk 912 (A.rs.length + ex.length) B = true := k11
  have hlen : B.rs.length = A.rs.length + ex.length := List.length_append
  have hblk : blks (A.rs.length + ex.length) B g = [] := by
    refine List.drop_eq_nil_of_le ?_
    unfold Cut.regions
    rw [List.length_map, hlen]
  -- the regions, old and new
  have hold : ∀ {r}, r < A.rs.length → (B.regions g)[r]? = (A.regions g)[r]? := fun {r} h ↦ by
    rw [Cut.regions_get, Cut.regions_get]
    show ((A.rs ++ ex)[r]?).map _ = _
    rw [List.getElem?_append_left h]
  have hnew : ∀ {r b n}, A.rs.length ≤ r → (B.regions g)[r]? = some (b, n) → ∃ q ∈ ex, b = g q.1 ∧ n = q.2 :=
      fun {r b n} h h' ↦ by
    rw [Cut.regions_get] at h'
    change ((A.rs ++ ex)[r]?).map _ = _ at h'
    rw [List.getElem?_append_right h] at h'
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h'
    cases he
    exact ⟨q, List.mem_of_getElem? hq, rfl, rfl⟩
  have hpos : ∀ {r b n}, r < A.rs.length → (A.regions g)[r]? = some (b, n) → 0 < n := fun {r b n} _ h' ↦ by
    rw [Cut.regions_get] at h'
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h'
    cases he
    exact k9 q (List.mem_of_getElem? hq)
  have r0 : (A.regions g)[0]? = some ((lz rt S σ0 m0).base, 920) := by
    have : A.rs[0]? = some (17, 920) := by
      rw [← List.getElem?_take_of_lt (j := 2) (by omega), k2]
      rfl
    rw [Cut.regions_get, this]
    show some (g 17, 920) = some ((lz rt S σ0 m0).base, 920)
    unfold Pm.base
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have r1 : (A.regions g)[1]? = some (reg m0 .rdi, 208) := by
    have : A.rs[1]? = some (5, 208) := by
      rw [← List.getElem?_take_of_lt (j := 2) (by omega), k2]
      rfl
    rw [Cut.regions_get, this]
    exact congrArg (fun x ↦ some (x, 208)) (hA.fixed.regs .rdi)
  obtain ⟨s1, s2, s3, s4⟩ := e.ok.stack
  have hfr : ∀ a, InRange (lz rt S σ0 m0).base 920 a → scratchRet m0 S a := fun a ha ↦ by
    simp only at s1 s2 s3 s4
    rw [ProverX64V3Clmul.KeccakGkr.inRange_num s4 (by omega)] at ha
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff s1 s2]
    omega
  have hxr : ∀ q ∈ ex, 0 < q.2 := k8
  refine AtO.mk e.ok (by rw [hblk]; exact H) hA.pc hA.fixed (Cut2.match_of (fun q hq ↦ hr q hq) (fun w hw' j hj ↦ ?_)
    (fun q hq ↦ ?_) ha (fun q hq ↦ nomatch hq) hb) hrB (fun r hr' ↦ ?_) k4 (fun a ha' ↦ ?_) (fun r hr' b n hb' ↦ ?_)
      fun r r2 b b2 n n2 hr' hr2 hro hne hb' hb2 ↦ ?_
  · rcases hw w hw' with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have := hA.m.known w h1 j hj
      rw [show ((plusC A ex ret regs ws bd al).env g st.data _).base w.r = _ from plus_base h2]
      rw [show w.v.eval ((plusC A ex ret regs ws bd al).env g st.data _) = _ from plus_eval h3]
      exact this
    · rw [h1] at hj
      have := ProverAsm.Bus.X64.bytes_of_usizeAt h2 j hj
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · obtain ⟨h1, h2⟩ := k10 q hq
    exact (plus_base h1).trans (hA.m.labels q.1 q.2 h2)
  · obtain rfl := List.mem_singleton.mp hr'
    refine ⟨by omega, fun b hb' ↦ ?_⟩
    rw [hold (by omega), r1] at hb'
    cases hb'
    exact List.mem_singleton_self _
  · refine ⟨(1, 0, 208), k5, reg m0 .rdi, 208, ?_, ?_⟩
    · exact (hold (by omega)).trans r1
    · have h := inRegions_one.mp ha'
      have hnw := (e.obj.each _ List.mem_cons_self).2.1
      have := (ProverX64V3Clmul.Runtime.inRange_iff hnw).mp h
      exact ⟨by simpa using this.1, this.2⟩
  · by_cases hlt : r < A.rs.length
    · rw [hold hlt] at hb'
      exact ⟨hpos hlt hb', hA.wf.noWrap r b n hb', hA.outer r b n hb' (by rw [k3]; exact List.not_mem_nil)⟩
    · obtain ⟨q, hq, rfl, rfl⟩ := hnew (Nat.not_lt.mp hlt) hb'
      obtain ⟨h1, h2⟩ := hex q hq
      refine ⟨hxr q hq, h1, fun i hi h ↦ ?_⟩
      obtain ⟨h3, h4, -⟩ := h2 _ (inRange_base hi)
      rcases h with h | h
      · exact h3 h
      · refine h4 ?_
        replace h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 912) (g q.1 + BitVec.ofNat 64 i) := h
        simp only at s1 s2 s3 s4
        rw [ProverX64V3Clmul.KeccakGkr.inRange_num (ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le s1) (by omega)] at h
        rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff s1 s2]
        omega
  · have hroA : ∀ {r}, r < A.rs.length → r ∉ B.ro → r = 0 ∨ r = 1 := fun {r} h h' ↦ by
      rcases k7 r (List.mem_range.mpr h) with h | h
      · omega
      · exact absurd (List.mem_append_left _ h) h'
    have hltr : r < A.rs.length := by
      by_contra h
      exact hro (List.mem_append_right _ (List.mem_range'_1.mpr ⟨Nat.not_lt.mp h, hr'⟩))
    by_cases hlt2 : r2 < A.rs.length
    · rw [hold hltr] at hb'
      rw [hold hlt2] at hb2
      exact hA.wf.disjointOf r r2 b b2 n n2 (fun h ↦ hro (List.mem_append_left _ h)) hne hb' hb2
    · obtain ⟨q, hq, rfl, rfl⟩ := hnew (Nat.not_lt.mp hlt2) hb2
      obtain ⟨h1, h2⟩ := hex q hq
      rw [hold hltr] at hb'
      refine apart_of_disjoint (hA.wf.noWrap r b n hb') h1 (hpos hltr hb') (hxr q hq) fun a ha1 ha2 ↦ ?_
      obtain ⟨-, h4, h5⟩ := h2 a ha2
      rcases hroA hltr hro with rfl | rfl
      · rw [r0] at hb'
        cases hb'
        exact h4 (hfr a ha1)
      · rw [r1] at hb'
        cases hb'
        exact h5 ha1

end

end ProverAsm.Bus.X64.LayoutOf.Tail
