module

public import X86.Pilot.FvPOutErr

/-!
# `leanvm_fv_prove`: the success's drops

From the second `memcpy`'s return (1635) to the epilogue (1104): the encodings' buffers freed, the proof, the claims,
the children and their buffer, the program dropped, each as in `FvPOutErr`, the output's bytes and the frame's word at
32 (the claims' buffer, saved at 1629) kept by each call (`keepX`). `okTail`: the whole tail, at the epilogue with RBX
the answer's word and the output written.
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

/-- The output's bytes and the frame's word at 32 are neither the call slot nor what a drop writes. -/
theorem keepX (hpre : Pre K Kn M m) {q : BitVec 64} (hq : InRange (oP m) (oN m) q ∨ InRange (fa m 32) 8 q) :
    ¬(InRange (G m - 8#64) 8 q ∨ Cal K m q) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := nums hpre
  have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
    rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
  have hd : (m.dmem.get? q).isSome := by
    rcases hq with h | h
    · exact in_mapped hpre.oMap h
    · rw [show fa m 32 = G m + BitVec.ofNat 64 32 from rfl, inRange_add_iff (by rw [n5]; omega), n5] at h
      exact win_data hpre (by rw [n4]; omega)
  have hq' : ((oP m).toNat ≤ q.toNat ∧ q.toNat < (oP m).toNat + oN m) ∨
      ((rspOf m).toNat - 19656 + 32 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656 + 40) := by
    rcases hq with h | h
    · exact .inl ((inRange_iff n7).mp h)
    · rw [show fa m 32 = G m + BitVec.ofNat 64 32 from rfl, inRange_add_iff (by rw [n5]; omega), n5] at h
      exact .inr h
  rintro (h | h | h | h)
  · rw [inRange_iff (by rw [h8]; omega), h8] at h; omega
  · unfold frame at h
    rw [inRange_iff (by rw [n4]; omega), n4] at h; omega
  · rw [inRange_iff n8] at h; omega
  · rw [h] at hd; cases hd

theorem out_keep (hpre : Pre K Kn M m) {d d' : DataMem} {bs : List UInt8} (hb : BytesAt d (oP m) bs)
    (hl : bs.length ≤ oN m) (hs : SameOutside d d' (fun q => InRange (G m - 8#64) 8 q ∨ Cal K m q)) :
    BytesAt d' (oP m) bs := fun i hi => by
  rw [hs _ (keepX hpre (.inl (inRange_add hpre.oNw (by omega))))]
  exact hb i hi

theorem w32_keep (hpre : Pre K Kn M m) {d d' : DataMem}
    (hs : SameOutside d d' (fun q => InRange (G m - 8#64) 8 q ∨ Cal K m q)) :
    word d' (fa m 32) = word d (fa m 32) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  refine word_congr fun i hi => hs _ (keepX hpre (.inr ?_))
  rw [show fa m 32 = G m + BitVec.ofNat 64 32 from rfl, ← add_ofNat_add, inRange_add_iff (by rw [n5]; omega),
    toNat_add_ofNat _ _ (by rw [n5]; omega), n5]
  omega

/-- **An optional `free`** of the register-held buffer, at 1635. -/
theorem s1635 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1635 (optF c a ++ L) ws st)
    (h13 : reg st.data .r13 = c) (h14 : reg st.data .r14 = a) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1639 L ws st' → CS st st' →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (G m - 8#64) 8 q ∨ Cal K m q) →
      Eventually stepX R st') : Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (Host.addrOf (k + 1639)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1639)).toBitVec
  ok_split f1635 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1635 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have hc := hh.2.1.1
    dsimp only at hc
    rw [regZ, beq_iff_eq] at hc
    have hc0 : c = 0 := h13 ▸ hc
    rw [hc0, optF_zero] at hT
    obtain ⟨hT1, hd⟩ := leafAt hpre hT hh rfl a0 m0
    exact cont st1 hT1 (cs_of hh.1 k0) (SameOutside.of_eq hd _)
  · have hc := hh.2.1.1
    dsimp only at hc
    rw [regZ, beq_eq_false_iff_ne] at hc
    have hc0 : c ≠ 0 := h13 ▸ hc
    rw [optF_ne a L hc0] at hT
    exact leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans h14) (fun h => (rsi_not rfl h).elim) hws hs.fr
      fun st' hT' hcs hso => cont st' hT' (CS.trans (cs_of hh.1 k1) hcs) hso

/-- **An optional `free`** of the claims' buffer, at 1639: its capacity at 6384, its pointer at 32. -/
theorem s1639 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1639 (optF c a ++ L) ws st)
    (hc : (6384, c) ∈ ws) (ha : word st.data.dmem (fa m 32) = a) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1644 L ws st' → CS st st' →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (G m - 8#64) 8 q ∨ Cal K m q) →
      Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1644)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1644)).toBitVec
  have hlc := ld hpre hk hT.ws hc (by decide) (Host.addrOf (k + 1644)).toBitVec
  ok_split f1639 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1639 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_iff_eq, hlc] at h0
    rw [h0, optF_zero] at hT
    obtain ⟨hT1, hd⟩ := leafAt hpre hT hh rfl a0 m0
    exact cont st1 hT1 (cs_of hh.1 k0) (SameOutside.of_eq hd _)
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_eq_false_iff_ne, hlc] at h0
    rw [optF_ne a L h0] at hT
    have hdi : reg st1.data .rdi = a :=
      (hh.1.regs .rdi _ d1).trans ((E_load hpre hk _ (o := 32) (by decide)).trans ha)
    exact leafDrop hpre hT hh rfl c1 v1 hdi (fun h => (rsi_not rfl h).elim) hws hs.fr
      fun st' hT' hcs hso => cont st' hT' (CS.trans (cs_of hh.1 k1) hcs) hso

/-- The steps' common continuation: a point, the callee-saved registers kept, the frame outside the call slot and
the drops' writes kept. -/
def Nx (k K : Nat) (m : MachineData) (j : Nat) (L : List Pd) (ws : List (Nat × BitVec 64)) (st : MachineState)
    (R : MachineState → Prop) : Prop :=
  ∀ st', TP k K m j L ws st' → CS st st' →
    SameOutside st.data.dmem st'.data.dmem (fun q => InRange (G m - 8#64) 8 q ∨ Cal K m q) → Eventually stepX R st'

/-- **The proof's drop**, at 1644. -/
theorem s1644 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1644 (apP m :: L) ws st) (hws : WsOk ws)
    {R : MachineState → Prop} (cont : Nx k K m 1647 L ws st R) : Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (Host.addrOf (k + 1647)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1647)).toBitVec
  ok_split f1644 with c0 v0 k0 d0
  refine walk_then hp w1644 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  exact leafDrop hpre hT hh rfl c0 v0 ((hh.1.regs .rdi _ d0).trans (fa_ptr m 1920))
    (fun h => (rsi_not rfl h).elim) hws hs.ap fun st' hT' hcs hso => cont st' hT' (CS.trans (cs_of hh.1 k0) hcs) hso

/-- **The claims' drop**, at 1647. -/
theorem s1647 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1647 (clP m :: L) ws st) (hws : WsOk ws)
    {R : MachineState → Prop} (cont : Nx k K m 1649 L ws st R) : Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (Host.addrOf (k + 1649)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1649)).toBitVec
  ok_split f1647 with c0 v0 k0 d0
  refine walk_then hp w1647 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  exact leafDrop hpre hT hh rfl c0 v0 ((hh.1.regs .rdi _ d0).trans (fa_ptr m 11792))
    (fun h => (rsi_not rfl h).elim) hws hs.cl fun st' hT' hcs hso => cont st' hT' (CS.trans (cs_of hh.1 k0) hcs) hso

/-- **The children's drop**, at 1649. -/
theorem s1649 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {a n : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1649 (chP a n :: L) ws st)
    (ha : (24, a) ∈ ws) (hn : (40, n) ∈ ws) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : Nx k K m 1652 L ws st R) : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1652)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1652)).toBitVec
  ok_split f1649 with c0 v0 k0 d0 e0
  refine walk_then hp w1649 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  have hdi : reg st1.data .rdi = a := (hh.1.regs .rdi _ d0).trans (ld hpre hk hT.ws ha (by decide) _)
  have hsi : reg st1.data .rsi = n := (hh.1.regs .rsi _ e0).trans (ld hpre hk hT.ws hn (by decide) _)
  exact leafDrop hpre hT hh rfl c0 v0 hdi (fun _ => hsi) hws hs.ch
    fun st' hT' hcs hso => cont st' hT' (CS.trans (cs_of hh.1 k0) hcs) hso

/-- **The children's buffer freed** if RBP is not zero, at 1652. -/
theorem s1652 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {c a : BitVec 64} {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1652 (optF c a ++ L) ws st)
    (hbp : reg st.data .rbp = c) (ha : (24, a) ∈ ws) (hws : WsOk ws) {R : MachineState → Prop}
    (cont : Nx k K m 1656 L ws st R) : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1656)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1656)).toBitVec
  ok_split f1652 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1652 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have hc := hh.2.1.1
    dsimp only at hc
    rw [regZ, beq_iff_eq] at hc
    have hc0 : c = 0 := hbp ▸ hc
    rw [hc0, optF_zero] at hT
    obtain ⟨hT1, hd⟩ := leafAt hpre hT hh rfl a0 m0
    exact cont st1 hT1 (cs_of hh.1 k0) (SameOutside.of_eq hd _)
  · have hc := hh.2.1.1
    dsimp only at hc
    rw [regZ, beq_eq_false_iff_ne] at hc
    have hc0 : c ≠ 0 := hbp ▸ hc
    rw [optF_ne a L hc0] at hT
    exact leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans (ld hpre hk hT.ws ha (by decide) _))
      (fun h => (rsi_not rfl h).elim) hws hs.fr fun st' hT' hcs hso => cont st' hT' (CS.trans (cs_of hh.1 k1) hcs) hso

/-- **The program's drop**, at 1656. -/
theorem s1656 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {L : List Pd}
    {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1656 (pgP m :: L) ws st) (hws : WsOk ws)
    {R : MachineState → Prop} (cont : Nx k K m 1659 L ws st R) : Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (Host.addrOf (k + 1659)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1659)).toBitVec
  ok_split f1656 with c0 v0 k0 d0
  refine walk_then hp w1656 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  exact leafDrop hpre hT hh rfl c0 v0 ((hh.1.regs .rdi _ d0).trans (fa_ptr m 6152))
    (fun h => (rsi_not rfl h).elim) hws hs.pg fun st' hT' hcs hso => cont st' hT' (CS.trans (cs_of hh.1 k0) hcs) hso

/-- **To the epilogue**, at 1659. -/
theorem s1659 (hp : Placed code k) (hpre : Pre K Kn M m) {L : List Pd} {ws : List (Nat × BitVec 64)}
    {st : MachineState} (hT : TP k K m 1659 L ws st) (hbx : reg st.data .rbx = retW (ans M m))
    (hout : ∀ out, ans M m = .ok out → BytesAt st.data.dmem (oP m) out) :
    Eventually stepX (At k K m 1104 (IRet M m)) st := by
  have hwf := E_wf hpre hT.bd.kept (0 : BitVec 64)
  have hm := E_match hT.bd.rsp (0 : BitVec 64)
  ok_split f1659 with a0 m0 k0
  refine walk_then hp w1659 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hT1, hd⟩ := leafAt hpre hT hh rfl a0 m0
  exact .done _ ⟨hT1.pc, hT1.bd, (cs_of hh.1 k0 .rbx rfl).trans hbx, fun out h => hd ▸ hout out h⟩

/-- **The success's tail** from 1635: the encodings' buffers, the proof, the claims, the children and their buffer,
the program, the epilogue; RBX and the output's bytes kept. -/
theorem okTail (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {pc pp cc cp a n c : BitVec 64}
    {ws : List (Nat × BitVec 64)} {st : MachineState}
    (hT : TP k K m 1635 (optF pc pp ++ (optF cc cp ++ dropsT m a n c)) ws st) (h13 : reg st.data .r13 = pc)
    (h14 : reg st.data .r14 = pp) (h32 : word st.data.dmem (fa m 32) = cp) (hcc : (6384, cc) ∈ ws)
    (ha : (24, a) ∈ ws) (hn : (40, n) ∈ ws) (hbp : reg st.data .rbp = c) (hws : WsOk ws) {out : List UInt8}
    (hans : ans M m = .ok out) (hbx : reg st.data .rbx = BitVec.ofNat 64 out.length)
    (hob : BytesAt st.data.dmem (oP m) out) (hol : out.length ≤ oN m) :
    Eventually stepX (At k K m 1104 (IRet M m)) st := by
  refine s1635 hp hpre hs hT h13 h14 hws fun s1 t1 c1 o1 => ?_
  refine s1639 hp hpre hs t1 hcc ((w32_keep hpre o1).trans h32) hws fun s2 t2 c2 o2 => ?_
  refine s1644 hp hpre hs t2 hws fun s3 t3 c3 o3 => s1647 hp hpre hs t3 hws fun s4 t4 c4 o4 => ?_
  refine s1649 hp hpre hs t4 ha hn hws fun s5 t5 c5 o5 => ?_
  have c15 := CS.trans (CS.trans (CS.trans (CS.trans c1 c2) c3) c4) c5
  refine s1652 hp hpre hs t5 ((c15 .rbp rfl).trans hbp) ha hws fun s6 t6 c6 o6 => ?_
  refine s1656 hp hpre hs t6 hws fun s7 t7 c7 o7 => s1659 hp hpre t7 ?_ fun o h => ?_
  · rw [hans]
    exact (c7 .rbx rfl).trans ((c6 .rbx rfl).trans ((c15 .rbx rfl).trans hbx))
  · rw [hans] at h
    cases h
    exact out_keep hpre (out_keep hpre (out_keep hpre (out_keep hpre (out_keep hpre (out_keep hpre (out_keep hpre
      hob hol o1) hol o2) hol o3) hol o4) hol o5) hol o6) hol o7

end

end

end X86.Pilot.FvPOut
