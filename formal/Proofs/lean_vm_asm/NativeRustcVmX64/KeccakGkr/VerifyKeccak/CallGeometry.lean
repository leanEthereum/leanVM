module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontState
public import NativeRustcVmX64.KeccakGkr.Common
public import NativeRustcVmX64.Got
public import NativeRustcVm.Layout.RepLemmas

/-! Transfer the verifier's stack, writable areas and read-only areas to calls inside its frame. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (off toNat_off inRange_iff')
open NativeVm.Model

public section

abbrev scratchRegion (m : MachineData) : Region :=
  ⟨keccakScratch m, NativeRustcVm.KeccakGkr.scratchBytes⟩

abbrev Within (r p : Region) : Prop :=
  p.addr.toNat ≤ r.addr.toNat ∧ r.addr.toNat + r.size ≤ p.addr.toNat + p.size

theorem within_self (r : Region) : Within r r := ⟨le_rfl, le_rfl⟩

theorem within_off {b : BitVec 64} {n o k : Nat} (hn : NativeRustcVm.NoWrap b n) (ho : o < n)
    (hk : o + k ≤ n) : Within ⟨off b o, k⟩ ⟨b, n⟩ := by
  have h : (off b o).toNat = b.toNat + o := toNat_off (by unfold NativeRustcVm.NoWrap at hn; omega)
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem within_ok {r p : Region} {d : DataMem} (h : Within r p) (hp : p.Ok d) : r.Ok d := by
  obtain ⟨hlo, hhi⟩ := h
  have he : r.addr = off p.addr (r.addr.toNat - p.addr.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_off (by have := r.addr.isLt; omega)]
    omega
  refine ⟨?_, by have := hp.2; unfold NativeRustcVm.NoWrap at *; omega⟩
  rw [he]
  exact mapped_off hp.1 (by omega)

theorem within_apart {r p r' p' : Region} (h : Within r p) (h' : Within r' p')
    (ha : NativeRustcVm.Apart p.addr p.size p'.addr p'.size) : NativeRustcVm.Apart r.addr r.size r'.addr r'.size := by
  obtain ⟨x, y⟩ := h
  obtain ⟨x', y'⟩ := h'
  unfold NativeRustcVm.Apart at *
  omega

theorem within_range {r p : Region} (h : Within r p) (hn : NativeRustcVm.NoWrap p.addr p.size)
    {q : BitVec 64} (hq : r.Holds q) : p.Holds q := by
  obtain ⟨hl, hh⟩ := h
  change NativeRustcVm.InRange r.addr r.size q at hq
  change NativeRustcVm.InRange p.addr p.size q
  have hr : NativeRustcVm.NoWrap r.addr r.size := by unfold NativeRustcVm.NoWrap at *; omega
  rw [inRange_iff' hr] at hq
  rw [inRange_iff' hn]
  omega

variable [Kraken.Labels] {m d : MachineData} {a : Region} {s : TState} {inst values : Array EW}

abbrev outerStack (m : MachineData) := stackRegion m verifyKeccakStack

abbrev outerReads (m : MachineData) (a : Region) (inst values : Array EW) : List Region :=
  [a, ewsRegion (reg m .rdx) inst.size, ewsRegion (reg m .r8) values.size] ++
    keccakTables ++ [argsRegion m 2]

theorem outer_areas (hp : VerifyKeccakPre a s inst values m) :
    Areas m verifyKeccakStack (frontWrites m) (outerReads m a inst values) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hA, _⟩ := hp
  exact hA

theorem outer_got (hp : VerifyKeccakPre a s inst values m) :
    GotAt m verifyKeccakStack ((frontWrites m ++ outerReads m a inst values).map fun r ↦ (r.addr, r.size))
      ["memcpy", "memset"] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hG⟩ := hp
  exact hG

structure CallGeometry (m d : MachineData) (a : Region) (inst values : Array EW) (n o : Nat) : Prop where
  frame : FrontBody m o d
  outer : VerifyKeccakPre a s inst values m
  sp : rspOf d = stackBelow m (frameSize - o)
  bound : frameSize - o + n ≤ verifyKeccakStack

variable {n o : Nat}

theorem CallGeometry.stack (g : CallGeometry (s := s) m d a inst values n o) : StackOk d n :=
  stackOk_callee g.outer.1 g.frame.fr.kept g.sp g.bound

theorem CallGeometry.stackWithin (g : CallGeometry (s := s) m d a inst values n o) :
    Within (stackRegion d n) (outerStack m) := by
  have h := g.outer.1.1
  have hf := g.bound
  have hd : (rspOf d).toNat = (rspOf m).toNat - (frameSize - o) := by
    rw [g.sp, stackBelow_toNat (by omega)]
  have hdn := g.stack.1
  unfold Within outerStack stackRegion
  simp only [stackBelow_toNat h, stackBelow_toNat hdn]
  exact ⟨by omega, by omega⟩

theorem CallGeometry.parentOk (g : CallGeometry (s := s) m d a inst values n o) {r : Region}
    (hr : r ∈ outerStack m :: (frontWrites m ++ outerReads m a inst values)) : r.Ok d.dmem := by
  rw [List.mem_cons] at hr
  have hk := g.frame.fr.kept
  rcases hr with rfl | hr
  · exact ⟨NativeRustcVm.Transcript.Mapped.keeps g.outer.1.2.2 hk, frame_noWrap g.outer.1 le_rfl⟩
  · have h := Areas.ok (outer_areas g.outer) hr
    exact ⟨NativeRustcVm.Transcript.Mapped.keeps h.1 hk, h.2⟩


/-- Every read in the entry contract is disjoint from all writes made so far. -/
theorem front_read {r : Region} (hp : VerifyKeccakPre a s inst values m) {o : Nat}
    (hb : FrontBody m o d) (hr : r ∈ outerReads m a inst values) :
    NativeRustcVm.Layout.Same m.dmem d.dmem r.addr r.size := by
  have hA := outer_areas hp
  have hn := (Areas.ok hA (List.mem_append_right _ hr)).2
  refine NativeRustcVm.Layout.Same.of_sameOutside hb.same fun j hj ↦ ?_
  rintro (⟨w, hw, hq⟩ | hq)
  · have hW := Areas.ok hA (List.mem_append_left _ hw)
    exact (Apart.symm' (Areas.apart_read hA hw hr)).not_inRange_add hn hW.2 hj hq
  · have hs := Apart.symm' (Areas.stack_read hA hr)
    exact hs.not_inRange_add hn (frame_noWrap hp.1 le_rfl) hj (inRange_mono' hq (by omega))

theorem CallGeometry.rc (g : CallGeometry (s := s) m d a inst values n o) : RcAt d n :=
  RcAt.callee g.outer.2.2.1 (front_read g.outer g.frame (r := rcRegion) (by simp [outerReads, keccakTables]))
    g.sp g.outer.1.1 g.bound

theorem CallGeometry.got (g : CallGeometry (s := s) m d a inst values n o) (rs : List Region)
    (hparts : ∀ r ∈ rs, ∃ p ∈ outerStack m :: (frontWrites m ++ outerReads m a inst values), Within r p) :
    GotAt d n (rs.map fun r ↦ (r.addr, r.size)) ["memcpy", "memset"] := by
  have hg := outer_got g.outer
  have hw (p : BitVec 64 × Nat) (hp : p ∈ (frontWrites m).map fun r ↦ (r.addr, r.size)) :
      NativeRustcVm.NoWrap p.1 p.2 := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact (Areas.ok (outer_areas g.outer) (List.mem_append_left _ hr)).2
  have hk := got_keep hg g.outer.1 (writes := (frontWrites m).map fun r ↦ (r.addr, r.size))
    (by intro p hp; rw [List.map_append]; exact List.mem_append_left _ hp) hw
    (g.frame.same.mono fun q hq ↦ hq.elim
      (fun ⟨r, hr, hi⟩ ↦ Or.inl ⟨(r.addr, r.size), List.mem_map_of_mem hr, hi⟩) Or.inr)
  refine got_callee hg hk g.sp g.outer.1.1 g.bound ?_
  intro l hl z hz
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
  obtain ⟨p, hp, hs⟩ := hparts r hr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Apart.sub (hg.1 l hl).2.2.1 hs.1 hs.2
  · exact Apart.sub ((hg.1 l hl).2.2.2 _ (List.mem_map_of_mem hp)) hs.1 hs.2

/-- The caller's footprint supplies mapping for every subregion used by a callee. -/
theorem CallGeometry.areas (g : CallGeometry (s := s) m d a inst values n o) {ws rs : List Region}
    (hparts : ∀ r ∈ ws ++ rs, ∃ p ∈ outerStack m :: (frontWrites m ++ outerReads m a inst values),
      Within r p)
    (hws : NativeRustcVm.Disjoint ws)
    (hstack : ∀ w ∈ ws ++ rs, NativeRustcVm.Apart (stackBelow d n) (n + 8) w.addr w.size)
    (hsep : ∀ w ∈ ws, ∀ r ∈ rs, NativeRustcVm.Apart w.addr w.size r.addr r.size) : Areas d n ws rs := by
  refine ⟨fun r hr ↦ ?_, .cons (fun w hw ↦ hstack w (List.mem_append_left _ hw)) hws, ?_⟩
  · obtain ⟨p, hp, hs⟩ := hparts r hr
    exact within_ok hs (g.parentOk hp)
  · intro w hw r hr
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hstack r (List.mem_append_right _ hr)
    · exact hsep w hw r hr

/-- A fixed local slice fits inside the original stack, and starts at or above the callee's RSP + 8. -/
theorem CallGeometry.localRegion (g : CallGeometry (s := s) m d a inst values n o)
    {j k : Nat} (hj : o + 8 ≤ j) (hk : j + k ≤ frameSize + 8) (hk' : 0 < k) :
    Within ⟨off (frontBase m) j, k⟩ (outerStack m) ∧
      NativeRustcVm.Apart (stackBelow d n) (n + 8) (off (frontBase m) j) k := by
  have hS := g.outer.1
  have hf : frameSize ≤ verifyKeccakStack := by decide +kernel
  have hF := hS.1
  have ht := hS.2.1
  have hsp := g.frame.fr.sp
  have hd := g.stack.1
  have hdn : (rspOf d).toNat = (rspOf m).toNat - frameSize + o := by
    rw [hsp, toNat_off (by rw [stackBelow_toNat (by omega)]; omega), stackBelow_toNat (by omega)]
  have hjn : (off (frontBase m) j).toNat = (rspOf m).toNat - frameSize + j := by
    unfold frontBase
    rw [toNat_off (by rw [stackBelow_toNat (by omega)]; omega), stackBelow_toNat (by omega)]
  unfold Within outerStack stackRegion NativeRustcVm.Apart
  simp only [hjn, stackBelow_toNat hS.1, stackBelow_toNat hd]
  exact ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak
