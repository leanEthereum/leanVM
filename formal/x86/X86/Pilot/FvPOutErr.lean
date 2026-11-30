module

public import X86.Pilot.FvPSteps
public import X86.Pilot.FvPOutWalks
public import X86.Sym.Gf2

/-!
# `leanvm_fv_prove`: the tail's drops

One step per walk of the tail (`FvPOutWalks`), from a point (`TP`) to the next: each `free` of a nonzero capacity's
buffer or drop is the first pending drop, made by `leafDrop`; a skipped `free` is `leafAt`. The error's index rides in
RBX's low byte (`low .W8`), set at 1581 and moved to RAX at 1258 (`toErr`). The steps keep the callee-saved registers
but where they say.
-/

namespace X86.Pilot.FvPOut

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOutWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel]
variable {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- Frame words a step keeps: off the word at 32, within the frame. -/
def WsOk (ws : List (Nat × BitVec 64)) : Prop := ∀ w ∈ ws, (w.1 + 8 ≤ 32 ∨ 40 ≤ w.1) ∧ w.1 + 8 ≤ frame

/-- The callee-saved registers kept. -/
def CS (st st' : MachineState) : Prop := ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r

omit [XHost] [AllocModel] in
theorem CS.trans {st1 st2 st3 : MachineState} (h1 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r)
    (h2 : ∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r) : CS st1 st3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

omit [XHost] in
theorem optF_zero (a : BitVec 64) (L : List Pd) : optF 0 a ++ L = L := by simp [optF]
omit [XHost] in
theorem optF_ne {c : BitVec 64} (a : BitVec 64) (L : List Pd) (h : c ≠ 0) : optF c a ++ L = frP a :: L := by
  unfold optF
  split
  · exact absurd ‹_› h
  · rfl

/-- A frame word as a walk loads it, from the point's words. -/
theorem ld {ws : List (Nat × BitVec 64)} {st : MachineState} (hpre : Pre K Kn M m) (hk : Kept m.dmem st.data.dmem)
    (hw : WordsAt st.data.dmem (G m) ws) {o : Nat} {v : BitVec 64} (hv : (o, v) ∈ ws) (ho : o + 24 ≤ 19680)
    (ret : BitVec 64) : (E m st.data ret).load 0 (o + 16) 8 = v :=
  (E_load hpre hk ret ho).trans (hw _ hv)

omit [XHost] [AllocModel] in
theorem fa_ptr (m : MachineData) (o : Nat) : G m - 16#64 + BitVec.ofNat 64 (o + 16) = fa m o := by
  unfold fa; bv_omega

omit [XHost] in
theorem rsi_not {p : Pd} (h : p.C.args = [.rdi]) : Reg64.rsi ∈ p.C.args → False := by rw [h]; simp

omit [AllocModel] in
theorem cs_of {d d1 : MachineData} {ret : BitVec 64} {S : SState} (hm : Match (E m d ret) S d1)
    (h : csK S = true) : ∀ r, calleeSaved r = true → reg d1 r = reg d r := cs_keep h hm

/-- **An optional `free`** of the register-held buffer, at 1566: R13 the capacity, R14 the buffer. -/
theorem s1566 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1566 (optF c a ++ L) ws st)
    (h13 : reg st.data .r13 = c) (h14 : reg st.data .r14 = a) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1571 L ws st' → CS st st' → Eventually stepX R st') : Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (Host.addrOf (k + 1571)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1571)).toBitVec
  ok_split f1566 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1566 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have hc := hh.2.1.1
    dsimp only at hc
    rw [regZ, beq_iff_eq] at hc
    have hc0 : c = 0 := h13 ▸ hc
    rw [hc0, optF_zero] at hT
    exact cont st1 (leafAt hpre hT hh rfl a0 m0).1 (cs_of hh.1 k0)
  · have hc := hh.2.1.1
    dsimp only at hc
    rw [regZ, beq_eq_false_iff_ne] at hc
    have hc0 : c ≠ 0 := h13 ▸ hc
    rw [optF_ne a L hc0] at hT
    refine leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans h14) (fun h => (rsi_not rfl h).elim) hws hs.fr
      fun st' hT' hcs _ => cont st' hT' (CS.trans (cs_of hh.1 k1) hcs)

/-- **An optional `free`** of the frame-held buffer, at 1571 (or 1639): its capacity at 6384, its buffer at 6392
(or the copy at 32). -/
theorem s1571 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1571 (optF c a ++ L) ws st)
    (hc : (6384, c) ∈ ws) (ha : (6392, a) ∈ ws) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1576 L ws st' → CS st st' → Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1576)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1576)).toBitVec
  have hlc := ld hpre hk hT.ws hc (by decide) (Host.addrOf (k + 1576)).toBitVec
  ok_split f1571 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1571 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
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

/-- **The proof's drop**, at 1576. -/
theorem s1576 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1576 (apP m :: L) ws st) (hws : WsOk ws)
    {R : MachineState → Prop} (cont : ∀ st', TP k K m 1579 L ws st' → CS st st' → Eventually stepX R st') :
    Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (Host.addrOf (k + 1579)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1579)).toBitVec
  ok_split f1576 with c0 v0 k0 d0
  refine walk_then hp w1576 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  refine leafDrop hpre hT hh rfl c0 v0 ((hh.1.regs .rdi _ d0).trans (fa_ptr m 1920))
    (fun h => (rsi_not rfl h).elim) hws hs.ap
    fun st' hT' hcs _ => cont st' hT' (CS.trans (cs_of hh.1 k0) hcs)

/-- **The claims' drop**, at 1579. -/
theorem s1579 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1579 (clP m :: L) ws st) (hws : WsOk ws)
    {R : MachineState → Prop} (cont : ∀ st', TP k K m 1581 L ws st' → CS st st' → Eventually stepX R st') :
    Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (Host.addrOf (k + 1581)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1581)).toBitVec
  ok_split f1579 with c0 v0 k0 d0
  refine walk_then hp w1579 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  refine leafDrop hpre hT hh rfl c0 v0 ((hh.1.regs .rdi _ d0).trans (fa_ptr m 11792))
    (fun h => (rsi_not rfl h).elim) hws hs.cl
    fun st' hT' hcs _ => cont st' hT' (CS.trans (cs_of hh.1 k0) hcs)

/-- **The children's drop** with `OutputTooSmall`, at 1581: RBX's low byte 3. -/
theorem s1581 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {a n : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1581 (chP a n :: L) ws st)
    (ha : (24, a) ∈ ws) (hn : (40, n) ∈ ws) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1616 L ws st' → (∀ r, calleeSaved r = true → r ≠ .rbx → reg st'.data r = reg st.data r) →
      low .W8 (reg st'.data .rbx) = BitVec.ofNat 8 3 → Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1616)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1616)).toBitVec
  ok_split f1581 with c0 v0 d0 e0 b0 k0
  refine walk_then hp w1581 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  have hdi : reg st1.data .rdi = a := (hh.1.regs .rdi _ d0).trans (ld hpre hk hT.ws ha (by decide) _)
  have hsi : reg st1.data .rsi = n := (hh.1.regs .rsi _ e0).trans (ld hpre hk hT.ws hn (by decide) _)
  refine leafDrop hpre hT hh rfl c0 v0 hdi (fun _ => hsi) hws hs.ch fun st' hT' hcs _ =>
    cont st' hT' (fun r hr hne => ?_) ?_
  · rw [hcs r hr]
    refine hh.1.regs r (.reg r) ?_
    have hk' := List.all_eq_true.mp k0
    cases r <;> first | exact absurd rfl hne | exact absurd hr (by decide) | exact beq_iff_eq.mp (hk' _ (by simp))
  · rw [hcs .rbx rfl, show reg st1.data .rbx = _ from hh.1.regs .rbx _ b0]
    show low .W8 ((reg st.data .rbx).replaceLow (low .W8 (BitVec.ofNat 64 3))) = _
    rw [Gf2.low8_replaceLow]
    rfl

/-- **The children's buffer freed** if its capacity (RBP) is not zero, at 1616; then 1620's jump. -/
theorem s1616 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1616 (optF c a ++ L) ws st)
    (hbp : reg st.data .rbp = c) (ha : (24, a) ∈ ws) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1254 L ws st' → CS st st' → Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1620)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1620)).toBitVec
  ok_split f1616 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1616 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have hc := hh.2.1.1
    dsimp only at hc
    rw [regZ, beq_iff_eq] at hc
    have hc0 : c = 0 := hbp ▸ hc
    rw [hc0, optF_zero] at hT
    exact cont st1 (leafAt hpre hT hh rfl a0 m0).1 (cs_of hh.1 k0)
  · have hc := hh.2.1.1
    dsimp only at hc
    rw [regZ, beq_eq_false_iff_ne] at hc
    have hc0 : c ≠ 0 := hbp ▸ hc
    rw [optF_ne a L hc0] at hT
    refine leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans (ld hpre hk hT.ws ha (by decide) _))
      (fun h => (rsi_not rfl h).elim) hws hs.fr fun st2 hT2 hcs2 _ => ?_
    have hwf2 := E_wf hpre hT2.bd.kept (0 : BitVec 64)
    have hm2 := E_match hT2.bd.rsp (0 : BitVec 64)
    ok_split f1620 with a2 m2 k2
    refine walk_then hp w1620 hwf2 (by walk_ret) hT2.pc hm2 ⟨fun st3 hh3 => ?_, trivial⟩
    exact cont st3 (leafAt hpre hT2 hh3 rfl a2 m2).1
      (CS.trans (CS.trans (cs_of hh.1 k1) hcs2) (cs_of hh3.1 k2))

/-- **The program's drop**, at 1254. -/
theorem s1254 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1254 (pgP m :: L) ws st) (hws : WsOk ws)
    {R : MachineState → Prop} (cont : ∀ st', TP k K m 1258 L ws st' → CS st st' → Eventually stepX R st') :
    Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (Host.addrOf (k + 1258)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1258)).toBitVec
  ok_split f1254 with c0 v0 k0 d0
  refine walk_then hp w1254 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  refine leafDrop hpre hT hh rfl c0 v0 ((hh.1.regs .rdi _ d0).trans (fa_ptr m 6152))
    (fun h => (rsi_not rfl h).elim) hws hs.pg
    fun st' hT' hcs _ => cont st' hT' (CS.trans (cs_of hh.1 k0) hcs)

/-- **The error's index to RAX**, at 1258: RBX's low byte. -/
theorem s1258 (hp : Placed code k) (hpre : Pre K Kn M m) {L : List Pd} {ws : List (Nat × BitVec 64)}
    {st : MachineState} (hT : TP k K m 1258 L ws st) {e : Err} (hans : ans M m = .error e)
    (hbx : low .W8 (reg st.data .rbx) = BitVec.ofNat 8 e.idx) : Eventually stepX (At k K m 1102 (IErr M m e)) st := by
  have hwf := E_wf hpre hT.bd.kept (0 : BitVec 64)
  have hm := E_match hT.bd.rsp (0 : BitVec 64)
  ok_split f1258 with a0 m0 k0 x0
  refine walk_then hp w1258 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  have hT1 := (leafAt hpre hT hh rfl a0 m0).1
  refine .done _ ⟨hT1.pc, hT1.bd, hans, ?_⟩
  rw [show reg st1.data .rax = _ from hh.1.regs .rax _ x0]
  show ext .W32 ((low .W8 (reg st.data .rbx)).zeroExtend 32) = _
  rw [hbx]
  cases e <;> rfl

/-- **The error's tail** from 1616: the children's buffer, the program, the index to RAX. -/
theorem errTail (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1616 (optF c a ++ [pgP m]) ws st)
    (hbp : reg st.data .rbp = c) (ha : (24, a) ∈ ws) (hws : WsOk ws) {e : Err} (hans : ans M m = .error e)
    (hbx : low .W8 (reg st.data .rbx) = BitVec.ofNat 8 e.idx) : Eventually stepX (At k K m 1102 (IErr M m e)) st :=
  s1616 hp hpre hs hT hbp ha hws fun st1 hT1 hc1 => s1254 hp hpre hs hT1 hws fun st2 hT2 hc2 =>
    s1258 hp hpre hT2 hans (by rw [hc2 .rbx rfl, hc1 .rbx rfl]; exact hbx)

/-- **`OutputTooSmall`'s tail** from 1566: the encodings' buffers, the proof, the claims, the children and their
buffer, the program, the index 3 to RAX. -/
theorem errStart (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {pc pp cc cp a n c : BitVec 64}
    {ws : List (Nat × BitVec 64)} {st : MachineState}
    (hT : TP k K m 1566 (optF pc pp ++ (optF cc cp ++ dropsT m a n c)) ws st) (h13 : reg st.data .r13 = pc)
    (h14 : reg st.data .r14 = pp) (hcc : (6384, cc) ∈ ws) (hcp : (6392, cp) ∈ ws) (ha : (24, a) ∈ ws)
    (hn : (40, n) ∈ ws) (hbp : reg st.data .rbp = c) (hws : WsOk ws) (hans : ans M m = .error .outputTooSmall) :
    Eventually stepX (At k K m 1102 (IErr M m .outputTooSmall)) st := by
  refine s1566 hp hpre hs hT h13 h14 hws fun s1 t1 c1 => s1571 hp hpre hs t1 hcc hcp hws fun s2 t2 c2 => ?_
  refine s1576 hp hpre hs t2 hws fun s3 t3 c3 => s1579 hp hpre hs t3 hws fun s4 t4 c4 => ?_
  refine s1581 hp hpre hs t4 ha hn hws fun s5 t5 c5 hb5 => ?_
  refine errTail hp hpre hs t5 ?_ ha hws hans hb5
  rw [c5 .rbp rfl (by decide), c4 .rbp rfl, c3 .rbp rfl, c2 .rbp rfl, c1 .rbp rfl, hbp]

end

end

end X86.Pilot.FvPOut
