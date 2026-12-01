module

public import X86.Pilot.LayBfKit
public import X86.Pilot.LayIface
public import X86.Pilot.LayFin

/-!
# `AdditiveNttF64::layers`: through `butterfly`

`butterfly` writes runs and the push's slot below the frame (`Xb`): every point's words and the pairs miss them
(`Mem.runs`, `VecAt.runs`, `frame_notXb`). `At174`: back from `butterfly`, the pair done.
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

def bfL : Label := X86.Code.F.Ntt_butterfly_924a78d6.sym

section
variable [AllocModel] [XHostV]

/-- What `butterfly` may write: runs' bytes, the push's slot. -/
def Xb (m : MachineData) (q : BitVec 64) : Prop := InRuns m q ∨ InRange (B m - BitVec.ofNat 64 8) 8 q

theorem slot_W {m : MachineData} (h : Pre m) {q : BitVec 64} (hq : InRange (B m - BitVec.ofNat 64 8) 8 q) :
    InRange (W m) (stack + 192) q := by
  have g := h.geo
  have gw := g.w
  have gb := g.b
  have gl := g.lo
  have gt := g.top
  have eb : (B m - BitVec.ofNat 64 8).toNat = (B m).toNat - 8 := toNat_below (by omega_only [gb, gl])
  rw [inRange_iff (by rw [eb]; omega_only [gb, gl, gt]), eb] at hq
  rw [inRange_iff (by omega_only [gw, gl, gt])]
  omega_only [hq, gw, gb, gl]

/-- A frame word at `o ≥ 8` misses `butterfly`'s bytes. -/
theorem frame_notXb {m : MachineData} (h : Pre m) {o i : Nat} (ho : 8 ≤ o) (ho' : o + 8 ≤ 168) (hi : i < 8) :
    ¬Xb m (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have g := h.geo
  have gw := g.w
  have gb := g.b
  have gl := g.lo
  have gt := g.top
  have e1 : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (B m).toNat + o + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [gb, gl, gt, ho', hi])]
    omega
  rintro (⟨k, hk, hx⟩ | hx)
  · have r := h.runs k hk
    have nk := r.nw
    have aw := r.w
    unfold NoWrap at nk
    unfold Apart at aw
    rw [inRange_iff nk, e1] at hx
    omega_only [hx, aw, gw, gb, gl, gt, ho', hi]
  · have eb : (B m - BitVec.ofNat 64 8).toNat = (B m).toNat - 8 := toNat_below (by omega_only [gb, gl])
    rw [inRange_iff (by rw [eb]; omega_only [gb, gl, gt]), eb, e1] at hx
    omega_only [hx, ho, gb, gl]

/-- **`Mem` through writes in runs and the stack** that miss its words. -/
theorem Mem.runs {m d d' : MachineData} {pb : BitVec 64} (h : Pre m) (hM : Mem m pb d) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → InRuns m q ∨ InRange (W m) (stack + 192) q)
    (hw : ∀ o ∈ memOffs, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : Mem m pb d' := by
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun i hi hx => by
    rcases hX _ hx with ⟨k, hk, hx⟩ | hx
    · have r := h.runs k hk
      exact not_inRange_of_apart r.g.symm base_nw r.nw hi hx
    · exact not_inRange_of_apart (h.stk.wG.symm.mono (Nat.le_refl _) (by omega)) base_nw
        (h.stk.wNw.mono (by omega)) hi hx
  exact ⟨hM.blk.congr hl hk,
    (hM.f.trans hf).mono fun q hq => hq.elim id fun hx => (hX q hx).elim .inl fun hx => .inr (.inr (.inl hx)),
    hM.cf.keep hf (fun p hp => hw p.1 (ws_mem hp)) hdf hk, hM.vec.keep hf fun p hp => hw p.1 (vec_mem hp)⟩

/-- The pairs through writes in runs and the stack. -/
theorem VecAt.runs {m d d' : MachineData} {pb : BitVec 64} {ps : List Pair} (h : Pre m) (hb : VBlk m pb d)
    (hv : VecAt d.dmem pb ps) (hlen : ps.length ≤ capOf m) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → InRuns m q ∨ InRange (W m) (stack + 192) q) :
    VecAt d'.dmem pb ps := by
  intro q hq
  have hg : gOf m ≠ 0 := fun hg => by
    unfold capOf at hlen
    rw [hg, Nat.zero_mul] at hlen
    omega
  obtain ⟨-, hF, -, -⟩ := hb.nz hg
  have key : ∀ o, o + 8 ≤ 24 → word d'.dmem (pb + BitVec.ofNat 64 (24 * q + o)) =
      word d.dmem (pb + BitVec.ofNat 64 (24 * q + o)) := fun o ho => hf.word fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hn : 24 * q + o + i < 24 * capOf m := by omega
    rcases hX _ hx with ⟨k, hk, hx⟩ | hx
    · exact fresh_notIn hF (h.runs k hk).map hn hx
    · exact fresh_notIn hF h.stk.wMap hn (inR_le hx (by omega))
  have k0 := key 0 (by decide)
  rw [Nat.add_zero] at k0
  obtain ⟨e0, e1, e2⟩ := hv q hq
  exact ⟨k0.trans e0, (key 8 (by decide)).trans e1, (key 16 (by decide)).trans e2⟩

/-- Back from `butterfly` (174), chunk `c`'s pair `p` done. -/
structure At174 (k : Nat) (m : MachineData) (pb : BitVec 64) (c p : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 174)
  lt : c < ncOf m
  plt : p < (P m).length
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  r13 : reg st.data .r13 = pb + BitVec.ofNat 64 (24 * p)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (128 * c)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (eOf m c)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (eOf m c - 128 * c)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (8 * (128 * c))
  r14 : reg st.data .r14 = rsOf m
  wds : WordsAt st.data.dmem (B m) (bw m pb)
  w32 : word st.data.dmem (B m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (128 * c + 128)
  w40 : word st.data.dmem (B m + BitVec.ofNat 64 40) = BitVec.ofNat 64 (ncOf m - c)
  mem : Mem m pb st.data
  vs : VecAt st.data.dmem pb (P m)
  runs : RunsAt m st.data.dmem c (p + 1)

end

end

end X86.Pilot.Lay
