module

public import X86.Pilot.FvPHdErr

/-!
# `leanvm_fv_prove`'s guest: the error's steps

From 1062: `s1062` (the slot at 11792 set, the buffers' words to RDI, RBX, R14, R15), `s1068` (the instructions'
buffer's `free`), `s1071` (`Drop_4`), `s1075` (the hints' buffer's `free`), `s1100` (the index): `errG`.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHdWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- The error's frame words: the instructions' vector's capacity and buffer, the hints' header. -/
def wsG (oc op hc hp hn : BitVec 64) : List (Nat × BitVec 64) :=
  [(480, oc), (488, op), (6384, hc), (6392, hp), (6400, hn)]

omit [XHost] [AllocModel] in
theorem wsG_ok (oc op hc hp hn : BitVec 64) : WsOk (wsG oc op hc hp hn) := by
  intro w hw
  simp only [wsG, List.mem_cons, List.not_mem_nil, or_false] at hw
  unfold frame
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega

theorem d4_n {a n : BitVec 64} : (d4P a n).n = 0 := rfl

/-- **The slot set**, at 1062: the instructions' buffer to RDI, the hints' header to RBX, R14, R15. -/
theorem s1062 (hp : Placed code k) (hpre : Pre K Kn M m) {oc op hc hp' hn : BitVec 64} {L : List Pd}
    {st : MachineState} (hT : TP k K m 1062 L (wsG oc op hc hp' hn) st) (hL : ∀ p ∈ L, p.n = 0)
    {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1068 L (wsG oc op hc hp' hn) st' → reg st'.data .rdi = op →
      reg st'.data .rbx = hp' → reg st'.data .r14 = hn → reg st'.data .r15 = hc → Eventually stepX R st') :
    Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (0 : BitVec 64)
  have hm := E_match hT.bd.rsp (0 : BitVec 64)
  ok_split f1062 with a0 rg ww di bx r14 r15 kp
  refine walk_then hp w1062 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  have hl : ∀ o v, (o, v) ∈ wsG oc op hc hp' hn → (E m st.data 0).load 0 (o + 16) 8 = v := fun o v h =>
    ld hpre hk hT.ws h (by simp [wsG] at h; omega) 0
  refine cont st1 (leafAtW hpre hT hh rfl a0 (o := 11792) (w := 8) ww (by omega) (by omega) hL
    (fun x hx => by simp only [wsG, List.mem_cons, List.not_mem_nil, or_false] at hx; unfold frame
                    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)).1
    ((hh.1.regs .rdi _ di).trans (hl 488 op (by simp [wsG])))
    ((hh.1.regs .rbx _ bx).trans (hl 6392 hp' (by simp [wsG])))
    ((hh.1.regs .r14 _ r14).trans (hl 6400 hn (by simp [wsG])))
    ((hh.1.regs .r15 _ r15).trans (hl 6384 hc (by simp [wsG])))

/-- **The instructions' buffer's `free`** if allocated, at 1068: RDI the buffer. -/
theorem s1068 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {oc op hc hp' hn : BitVec 64} {L : List Pd}
    {st : MachineState} (hT : TP k K m 1068 (optF oc op ++ L) (wsG oc op hc hp' hn) st) (hdi : reg st.data .rdi = op)
    {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1071 L (wsG oc op hc hp' hn) st' → CS st st' → Eventually stepX R st') :
    Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1071)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1071)).toBitVec
  have hlc := ld hpre hk hT.ws (o := 480) (v := oc) (by simp [wsG]) (by decide) (Host.addrOf (k + 1071)).toBitVec
  ok_split f1068 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1068 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_iff_eq, hlc] at h0
    rw [show optF oc op ++ L = L by rw [h0, optF_zero]] at hT
    exact cont st1 (leafAt hpre hT hh rfl a0 m0).1 (cs_of hh.1 k0)
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_eq_false_iff_ne, hlc] at h0
    rw [optF_ne op L h0] at hT
    refine leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans hdi)
      (fun h => (rsi_not rfl h).elim) (wsG_ok _ _ _ _ _) hs.fr
      fun st' hT' hcs _ => cont st' hT' (CS.trans (cs_of hh.1 k1) hcs)

/-- **The hints' elements' drop**, at 1071: RBX the buffer, R14 the count. -/
theorem s1071 (hp : Placed code k) (hpre : Pre K Kn M m)
    (hd4 : Spec (Labels.label X86.Code.F.Drop_4.sym) Drop4.Pre Drop4.Post) {oc op hc hp' hn : BitVec 64}
    {L : List Pd} {st : MachineState} (hT : TP k K m 1071 (d4P hp' hn :: L) (wsG oc op hc hp' hn) st)
    (hbx : reg st.data .rbx = hp') (h14 : reg st.data .r14 = hn) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1075 L (wsG oc op hc hp' hn) st' → CS st st' → Eventually stepX R st') :
    Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (Host.addrOf (k + 1075)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1075)).toBitVec
  ok_split f1071 with c0 v0 k0 d0 e0
  refine walk_then hp w1071 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  refine leafDrop hpre hT hh rfl c0 v0 ((hh.1.regs .rdi _ d0).trans hbx)
    (fun _ => (hh.1.regs .rsi _ e0).trans h14) (wsG_ok _ _ _ _ _) hd4
    fun st' hT' hcs _ => cont st' hT' (CS.trans (cs_of hh.1 k0) hcs)

/-- **The hints' buffer's `free`** if allocated, at 1075: R15 the capacity, RBX the buffer. -/
theorem s1075 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {oc op hc hp' hn : BitVec 64} {L : List Pd}
    {st : MachineState} (hT : TP k K m 1075 (optF hc hp' ++ L) (wsG oc op hc hp' hn) st)
    (hbx : reg st.data .rbx = hp') (h15 : reg st.data .r15 = hc) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1100 L (wsG oc op hc hp' hn) st' → Eventually stepX R st') :
    Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1100)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1100)).toBitVec
  ok_split f1075 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1075 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have hz := hh.2.1.1
    dsimp only at hz
    rw [regZ, beq_iff_eq] at hz
    have hc0 : hc = 0 := h15 ▸ hz
    rw [show optF hc hp' ++ L = L by rw [hc0, optF_zero]] at hT
    exact cont st1 (leafAt hpre hT hh rfl a0 m0).1
  · have hz := hh.2.1.1
    dsimp only at hz
    rw [regZ, beq_eq_false_iff_ne] at hz
    have hc0 : hc ≠ 0 := h15 ▸ hz
    rw [optF_ne hp' L hc0] at hT
    exact leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans hbx)
      (fun h => (rsi_not rfl h).elim) (wsG_ok _ _ _ _ _) hs.fr fun st' hT' _ _ => cont st' hT'

/-- **The index**, at 1100: RAX 0, `Error::Guest` at 1102. -/
theorem s1100 (hp : Placed code k) (hpre : Pre K Kn M m) {L : List Pd} {ws : List (Nat × BitVec 64)}
    {st : MachineState} (hT : TP k K m 1100 L ws st) (hans : ans M m = .error .guest) :
    Eventually stepX (At k K m 1102 (IErr M m .guest)) st := by
  have hwf := E_wf hpre hT.bd.kept (0 : BitVec 64)
  have hm := E_match hT.bd.rsp (0 : BitVec 64)
  ok_split f1100 with a0 m0 x0
  refine walk_then hp w1100 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  have hT1 := (leafAt hpre hT hh rfl a0 m0).1
  exact .done _ ⟨hT1.pc, hT1.bd, hans, hh.1.regs .rax _ x0⟩

/-- **The guest's error** from 1062: every pending drop made, `Error::Guest` at 1102. -/
theorem errG (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs)
    (hd4 : Spec (Labels.label X86.Code.F.Drop_4.sym) Drop4.Pre Drop4.Post) {oc op hc hp' hn : BitVec 64}
    {st : MachineState} (hT : TP k K m 1062 (optF oc op ++ d4P hp' hn :: optF hc hp') (wsG oc op hc hp' hn) st)
    (hans : ans M m = .error .guest) : Eventually stepX (At k K m 1102 (IErr M m .guest)) st := by
  have hL : ∀ p ∈ optF oc op ++ d4P hp' hn :: optF hc hp', p.n = 0 := by
    intro p hp
    simp only [optF, List.mem_append, List.mem_cons] at hp
    rcases hp with h | h | h
    · split at h
      · cases h
      · simp only [List.mem_singleton] at h; subst h; rfl
    · subst h; rfl
    · split at h
      · cases h
      · simp only [List.mem_singleton] at h; subst h; rfl
  refine s1062 hp hpre hT hL fun s1 t1 d1 b1 r14 r15 => s1068 hp hpre hs t1 d1 fun s2 t2 c2 => ?_
  refine s1071 hp hpre hd4 t2 (by rw [c2 .rbx rfl]; exact b1) (by rw [c2 .r14 rfl]; exact r14) fun s3 t3 c3 => ?_
  refine s1075 hp hpre hs (L := []) (by simpa using t3) (by rw [c3 .rbx rfl, c2 .rbx rfl]; exact b1)
    (by rw [c3 .r15 rfl, c2 .r15 rfl]; exact r15) fun s4 t4 => s1100 hp hpre t4 hans

end

end

end X86.Pilot.FvPHd
