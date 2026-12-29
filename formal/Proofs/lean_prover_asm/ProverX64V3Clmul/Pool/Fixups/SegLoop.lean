module

public import ProverX64V3Clmul.Pool.Fixups.Fixup

/-!
# A segment's fixups (x86-64)

`fixes_loop`: from fixup `i`'s head (`L12`) of a segment whose output holds its fixups and overlay
(`SegAt`), the machine runs the fixups from `i` on and reaches the segment's end (`L33`), memory
outside the frame the fixups' `rmw32`s from `i` on (`SegPost`); or it panics.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (WordAt AtStop rmw32 get?_rmw32 rmws_confined SegFixupsAt)
open ProverAsm.Model.Segments (RawTable Over Segment)

@[expose] public section

/-- The `rmw32`s of a list of counts and deltas, in order. -/
def rmws (L : List (BitVec 64 × Nat)) (d : DataMem) : DataMem :=
  L.foldl (fun d x ↦ rmw32 x.1 x.2 d) d

/-- After a run of fixups from `st0`: memory outside the frame the `rmw32`s `L` of `st0`'s, the
frame from region offset `64`, RSP, the frame mapped, the direction flag and `segKeep` as in
`st0`. -/
structure SegPost (m st0 : MachineData) (L : List (BitVec 64 × Nat)) (st : MachineData) :
    Prop where
  out : ∀ q, ¬ InFrame m q → st.dmem.get? q = (rmws L st0.dmem).get? q
  hi : ∀ j, 64 ≤ j → j < 216 → st.dmem.get? (fr m j) = st0.dmem.get? (fr m j)
  rsp : rspOf st = stackBelow m 200
  frame : Mapped st.dmem (stackBelow m 208) 216
  df : st.df = st0.df
  regs : ∀ r ∈ segKeep, reg st r = reg st0 r

end

public section

/-- **The `rmw32`s of counts outside the frame agree outside it** on memories that agree there. -/
theorem rmws_out {m : MachineData} {L : List (BitVec 64 × Nat)}
    (hL : ∀ x ∈ L, ∀ p, InRange x.1 4 p → ¬ InFrame m p) {d d' : DataMem}
    (h : ∀ q, ¬ InFrame m q → d.get? q = d'.get? q) :
    ∀ q, ¬ InFrame m q → (rmws L d).get? q = (rmws L d').get? q :=
  (rmws_confined (fun p ↦ ¬ InFrame m p) L hL).2 d d' h

/-- The segment's list from fixup `i` on: fixup `i`'s count and delta, then the rest. -/
theorem drop_list {s : Segment} {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)}
    (hl : l = List.ofFn fun i : Fin s.fixups.size ↦
      (addr i, ((s.overlay s.fixups[i].cell).map (·.delta)).getD 0 % 2 ^ 32))
    {i : Nat} (hi : i < s.fixups.size) :
    l.drop i = (addr i, deltaOf s i hi) :: l.drop (i + 1) := by
  have hlen : i < l.length := by rw [hl, List.length_ofFn]; exact hi
  rw [List.drop_eq_getElem_cons hlen]
  congr 1
  simp [hl, deltaOf]

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **A segment's fixups from `i` on**: from fixup `i`'s head, the segment's end with the fixups'
`rmw32`s from `i` on, or a panic. -/
theorem fixes_loop (hp : Placed code k) {m : MachineData} {o : BitVec 64} {s : Segment}
    {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64} {nch : Nat → Nat}
    {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)} (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m) (hSI : SegIn Rd Wr o fp ctrl s.fixups.size t.mask cp nch addr) :
    ∀ n i (st : MachineState), s.fixups.size - i = n + 1 → st.pc = Host.addrOf (k + 94) →
      rspOf st.data = stackBelow m 200 → Mapped st.data.dmem (stackBelow m 208) 216 →
      SegAt m st.data.dmem o s fp ctrl t cp nch addr l →
      reg st.data .rbx = foldC → reg st.data .rbp = ctrl →
      reg st.data .r10 = BitVec.ofNat 64 t.mask → reg st.data .r9 = cp 2 →
      reg st.data .r8 = fp + BitVec.ofNat 64 (12 * i) →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨
        (st'.pc = Host.addrOf (k + 284) ∧ SegPost m st.data (l.drop i) st'.data)) st
  | n, i, st, hn, hpc, hrsp, hf, h, hrbx, hrbp, hr10, hr9, hr8 => by
    have hi : i < s.fixups.size := by omega
    have hL : ∀ x ∈ l, ∀ p, InRange x.1 4 p → ¬ InFrame m p := fun x hx p hp ↦ by
      rw [h.seg.list, List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      have hj := (h.counts j j.isLt).2 (p - addr j).toNat hp
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hj
      exact hj.2
    have hdrop := drop_list h.seg.list hi
    refine Eventually.bindR (fix_spec hp hpc hrsp hf hnf hfr h hSI hi hrbx hrbp hr10 hr9 hr8)
      fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨hP, hpc1⟩
    · exact .done _ (.inl h1)
    have hreg : ∀ r ∈ segKeep, reg st1.data r = reg st.data r := hP.regs
    by_cases hlast : i + 1 = s.fixups.size
    · rw [ite_eq_left hlast] at hpc1
      have hnil : l.drop (i + 1) = [] := by
        apply List.drop_eq_nil_of_le
        rw [h.seg.list, List.length_ofFn]
        omega
      refine .done _ (.inr ⟨hpc1, fun q hq ↦ ?_, hP.hi, hP.rsp, hP.frame, hP.df, hreg⟩)
      rw [hP.out q hq, hdrop, hnil]
      rfl
    · rw [ite_eq_right hlast] at hpc1
      have h1 := h.after_fix hi hP
      refine (fixes_loop hp hnf hfr hSI (n - 1) (i + 1) st1 (by omega) hpc1 hP.rsp hP.frame h1
        ((hreg .rbx (by simp [segKeep])).trans hrbx) ((hreg .rbp (by simp [segKeep])).trans hrbp)
        ((hreg .r10 (by simp [segKeep])).trans hr10) ((hreg .r9 (by simp [segKeep])).trans hr9)
        (by rw [hP.r8, hr8, show 12 * (i + 1) = 12 * i + 12 by omega, BitVec.ofNat_add,
          BitVec.add_assoc])).monoR fun st' h' ↦ ?_
      rcases h' with h' | ⟨hpc', hS⟩
      · exact .inl h'
      refine .inr ⟨hpc', fun q hq ↦ ?_, fun j h1' h2' ↦ (hS.hi j h1' h2').trans (hP.hi j h1' h2'),
        hS.rsp, hS.frame, hS.df.trans hP.df, fun r hr ↦ (hS.regs r hr).trans (hreg r hr)⟩
      rw [hS.out q hq, rmws_out (fun x hx ↦ hL x (List.mem_of_mem_drop hx)) hP.out q hq, hdrop]
      rfl
  termination_by n => n
  decreasing_by omega

end

end ProverX64V3Clmul.Pool.Fixups
