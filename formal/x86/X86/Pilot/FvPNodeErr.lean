module

public import X86.Pilot.FvPOutErr
public import X86.Pilot.FvPNodeWalks

/-!
# `leanvm_fv_prove`: the trailing check's error

From 1230 (bytes left after the input): the leanSPHINCS and leanXMSS vectors' buffers freed if allocated (`s1230`,
`s1236`), the children dropped (`s1242`) and their buffer freed (`s1248`), RBX's low byte 1 (`s1252`), then the
program's drop and the index to RAX (`FvPOut.s1254`, `s1258`): `Error::Decode` at 1102 (`errE`).
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPNodeWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel]
variable {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **The leanSPHINCS buffer's `free`** if allocated, at 1230: its capacity at 168, its buffer at 176. -/
theorem s1230 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1230 (optF c a ++ L) ws st)
    (hc : (168, c) ∈ ws) (ha : (176, a) ∈ ws) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1236 L ws st' → CS st st' → Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1236)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1236)).toBitVec
  have hlc := ld hpre hk hT.ws hc (by decide) (Host.addrOf (k + 1236)).toBitVec
  ok_split f1230 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1230 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_iff_eq, hlc] at h0
    rw [h0, optF_zero] at hT
    exact cont st1 (leafAt hpre hT hh rfl a0 m0).1 (cs_of hh.1 k0)
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_eq_false_iff_ne, hlc] at h0
    rw [optF_ne a L h0] at hT
    refine leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans (ld hpre hk hT.ws ha (by decide) _))
      (fun h => (rsi_not rfl h).elim) hws hs.fr fun st' hT' hcs _ => cont st' hT' (CS.trans (cs_of hh.1 k1) hcs)

/-- **The leanXMSS buffer's `free`** if allocated, at 1236: its capacity at 144, its buffer at 152. -/
theorem s1236 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1236 (optF c a ++ L) ws st)
    (hc : (144, c) ∈ ws) (ha : (152, a) ∈ ws) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1242 L ws st' → CS st st' → Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1242)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1242)).toBitVec
  have hlc := ld hpre hk hT.ws hc (by decide) (Host.addrOf (k + 1242)).toBitVec
  ok_split f1236 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1236 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_iff_eq, hlc] at h0
    rw [h0, optF_zero] at hT
    exact cont st1 (leafAt hpre hT hh rfl a0 m0).1 (cs_of hh.1 k0)
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_eq_false_iff_ne, hlc] at h0
    rw [optF_ne a L h0] at hT
    refine leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans (ld hpre hk hT.ws ha (by decide) _))
      (fun h => (rsi_not rfl h).elim) hws hs.fr fun st' hT' hcs _ => cont st' hT' (CS.trans (cs_of hh.1 k1) hcs)

/-- **The children's drop**, at 1242: their buffer and count at 128 and 136; RBX the buffer. -/
theorem s1242 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {a n : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1242 (chP a n :: L) ws st)
    (ha : (128, a) ∈ ws) (hn : (136, n) ∈ ws) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1248 L ws st' → (∀ r, calleeSaved r = true → r ≠ .rbx → reg st'.data r = reg st.data r) →
      reg st'.data .rbx = a → Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1248)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1248)).toBitVec
  ok_split f1242 with c0 v0 d0 e0 b0 k0
  refine walk_then hp w1242 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  have hdi : reg st1.data .rdi = a := (hh.1.regs .rdi _ d0).trans (ld hpre hk hT.ws ha (by decide) _)
  have hsi : reg st1.data .rsi = n := (hh.1.regs .rsi _ e0).trans (ld hpre hk hT.ws hn (by decide) _)
  refine leafDrop hpre hT hh rfl c0 v0 hdi (fun _ => hsi) hws hs.ch fun st' hT' hcs _ =>
    cont st' hT' (fun r hr hne => ?_) ?_
  · rw [hcs r hr]
    refine hh.1.regs r (.reg r) ?_
    have hk' := List.all_eq_true.mp k0
    cases r <;> first | exact absurd rfl hne | exact absurd hr (by decide) | exact beq_iff_eq.mp (hk' _ (by simp))
  · rw [hcs .rbx rfl]
    exact (hh.1.regs .rbx _ b0).trans (ld hpre hk hT.ws ha (by decide) _)

/-- **The children's buffer's `free`** if allocated, at 1248: its capacity at 120, RBX the buffer. -/
theorem s1248 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1248 (optF c a ++ L) ws st)
    (hc : (120, c) ∈ ws) (hbx : reg st.data .rbx = a) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1252 L ws st' → CS st st' → Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1252)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1252)).toBitVec
  have hlc := ld hpre hk hT.ws hc (by decide) (Host.addrOf (k + 1252)).toBitVec
  ok_split f1248 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1248 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_iff_eq, hlc] at h0
    rw [h0, optF_zero] at hT
    exact cont st1 (leafAt hpre hT hh rfl a0 m0).1 (cs_of hh.1 k0)
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_eq_false_iff_ne, hlc] at h0
    rw [optF_ne a L h0] at hT
    refine leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans hbx)
      (fun h => (rsi_not rfl h).elim) hws hs.fr fun st' hT' hcs _ => cont st' hT' (CS.trans (cs_of hh.1 k1) hcs)

/-- **The error's index**, at 1252: RBX's low byte 1. -/
theorem s1252 (hp : Placed code k) (hpre : Pre K Kn M m) {L : List Pd} {ws : List (Nat × BitVec 64)}
    {st : MachineState} (hT : TP k K m 1252 L ws st) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1254 L ws st' → low .W8 (reg st'.data .rbx) = BitVec.ofNat 8 1 → Eventually stepX R st') :
    Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (0 : BitVec 64)
  have hm := E_match hT.bd.rsp (0 : BitVec 64)
  ok_split f1252 with a0 m0 b0 k0
  refine walk_then hp w1252 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  refine cont st1 (leafAt hpre hT hh rfl a0 m0).1 ?_
  rw [show reg st1.data .rbx = _ from hh.1.regs .rbx _ b0]
  show low .W8 ((reg st.data .rbx).replaceLow (low .W8 (BitVec.ofNat 64 1))) = _
  rw [Gf2.low8_replaceLow]
  rfl

/-- **The trailing check's error** from 1230: every pending drop made, `Error::Decode` at 1102. -/
theorem errE (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {cs ps cx px a n c : BitVec 64}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1230 (dropsE m cs ps cx px a n c) ws st)
    (h168 : (168, cs) ∈ ws) (h176 : (176, ps) ∈ ws) (h144 : (144, cx) ∈ ws) (h152 : (152, px) ∈ ws)
    (h120 : (120, c) ∈ ws) (h128 : (128, a) ∈ ws) (h136 : (136, n) ∈ ws) (hws : WsOk ws)
    (hans : ans M m = .error .decode) : Eventually stepX (At k K m 1102 (IErr M m .decode)) st := by
  unfold dropsE at hT
  rw [List.append_assoc, List.append_assoc] at hT
  refine s1230 hp hpre hs hT h168 h176 hws fun s1 t1 _ => s1236 hp hpre hs t1 h144 h152 hws fun s2 t2 _ => ?_
  refine s1242 hp hpre hs t2 h128 h136 hws fun s3 t3 _ hb3 => s1248 hp hpre hs t3 h120 hb3 hws fun s4 t4 _ => ?_
  exact s1252 hp hpre t4 fun s5 t5 hb5 => s1254 hp hpre hs t5 hws fun s6 t6 c6 =>
    s1258 hp hpre t6 hans (by rw [c6 .rbx rfl]; exact hb5)

end

end

end X86.Pilot.FvPNode
