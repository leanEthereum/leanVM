module

public import ProverX64V3Clmul.Ntt.Transform.ValHoJob
public import ProverX64V3Clmul.Ntt.Transform.ValLinMap
public import ProverX64V3Clmul.Ntt.Transform.Run

/-!
# The hand-over's job's context at its dispatch's head (`c1231`)

`HandOver.HoJobAt`'s fields on the sink and the job's regions, for `Call.hoArgs`, from `transform`'s precondition
(`Pre`) and a call of its contract (`Call.Of`):

- `Pre.heapReads`: the heap reads only the sink's bytes and its blocks (`TransformPre`'s `HeapReads`);
- `Pre.win_off_J`: the window's words are none of the sink's bytes (`transformWrites`);
- `Call.ho_seq`: the sink's calls compose in a row, the window the caller's bytes (`SinkSeq.of_composes`);
- `Call.ho_nw`: the job's regions do not wrap;
- `Call.ho_rsJ`: the job's regions are none of the sink's bytes, for the sink's `call` slot off them (`hslot`, a
  clause of the held draft R1'(a) rev 3, a named hypothesis here).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

section
variable [Host] {c : Call}

/-- **The job's heap reads only the sink's bytes and its blocks** (`TransformPre`). -/
theorem Pre.heapReads (h : Pre c) : HeapReads c.J c.H := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := h.pre
  exact hR

/-- **The window's words are none of the sink's bytes**: `transform` writes them (`transformWrites`). -/
theorem Pre.win_off_J (h : Pre c) {p : BitVec 64} (hp : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p) :
    ¬ c.J p := by
  obtain ⟨-, -, -, -, -, -, hW, -⟩ := h.pre
  exact hW p (wr_tw (.inr (.inl hp)))

/-- **The sink's calls compose in a row** for the hand-over's job, the window's words the caller's bytes. -/
theorem Call.ho_seq (h : Pre c) (hcomp : c.j.Composes c.J c.H)
    (hwF : ∀ p, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p → ¬ c.j.Fresh p) :
    SinkSeq c.hoArgs.j c.hoArgs.J c.hoArgs.H (InRange c.hoArgs.w (8 * (c.hoArgs.held * c.hoArgs.numNtts))) :=
  SinkSeq.of_composes hcomp h.heapReads (fun _ hp ↦ h.win_off_J hp) hwF

/-- **The job's regions do not wrap**: the frame's (`StackOk`), the sink's `call` slot (`VtableSlotAt`), the
window's words (`WindowAt`). -/
theorem Call.ho_nw (h : Pre c) : ∀ r ∈ c.hoArgs.rs, NoWrap r.1 r.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hvt, -⟩ := h.pre
  intro r hr
  simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.frame_nw (o := 176) (n := 8) (by decide) (by decide)
  · exact h.frame_nw (o := 88) (n := 16) (by decide) (by decide)
  · exact h.frame_nw (o := 296) (n := 8) (by decide) (by decide)
  · exact h.frame_nw (o := 216) (n := 24) (by decide) (by decide)
  · exact h.frame_nw (o := 328) (n := 32) (by decide) (by decide)
  · exact h.frame_nw (o := 128) (n := 8) (by decide) (by decide)
  · exact h.frame_nw (o := 152) (n := 1) (by decide) (by decide)
  · have hn := hvt.2
    unfold NoWrap at hn ⊢
    show (c.a.sink.vtable + BitVec.ofNat 64 vtableCall).toNat + 8 ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show vtableCall < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · exact h.win_noWrap

/-- **The job's regions are none of the sink's bytes**: the frame's (`TransformPre`), the window's words
(`Pre.win_off_J`), the sink's `call` slot by `hslot` (the held draft R1'(a) rev 3's clause: the slot off `J`). -/
theorem Call.ho_rsJ (h : Pre c)
    (hslot : ∀ p, InRange (c.a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 p → ¬ c.J p) :
    ∀ p, InRegions c.hoArgs.rs p → ¬ c.hoArgs.J p := by
  rintro p ⟨r, hr, hin⟩
  simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.frame_off_J (h.frame_sr (o := 176) (n := 8) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 88) (n := 16) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 296) (n := 8) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 216) (n := 24) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 328) (n := 32) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 128) (n := 8) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 152) (n := 1) (by decide) hin)
  · exact hslot p hin
  · exact h.win_off_J hin

omit [Host] in
/-- **The job's environment is the site's** (`hoK.e`, the kit's `184`), the kit's frame at the cut's ghosts
(`kbase g`) and region `0` at `transform`'s frame. -/
theorem Call.ho_envEq [Kraken.Labels] {kc : ProverX64V3Clmul.DispKit.DispCtx} {g : Nat → BitVec 64}
    (hb : kc.base = kbase g) (h17 : g 17 = c.tpB) : c.hoArgs.env = hoK.e kc := by
  have e : kbase g = kbase (fun _ ↦ c.tpB) := by unfold kbase; rw [h17]
  show c.tpB + BitVec.ofNat 64 176 = kc.base + BitVec.ofNat 64 184
  rw [hb, e]
  exact (kbase_off (fun _ ↦ c.tpB) 176).symm

end

end

end ProverX64V3Clmul.Ntt.Transform
