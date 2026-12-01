module

public import X86.Pilot.TransposeBytesWalksG
public import X86.Pilot.TransposeBytesWalksT0
public import X86.Pilot.TransposeBytesWalksT1
public import X86.Pilot.Memcpy
public import X86.Spec.CallStep

/-!
# Pilot: `stable_primitives::field::lanes::x86::transpose_bytes`, a 16 by 64 byte transpose

`transpose_bytes(rows)` (`crates/stable_prover/primitives/src/field/lanes/x86.rs`): byte `b` of output column `n` is
byte `n` of row `b`. The binary copies the rows into its frame, then for each half `h` gathers half `h` of the rows in
bit-reversed order, runs four rounds of unpacks over it in place and copies it to `out[h]`, then gathers the 64
columns into a staging buffer it copies out: seven `memcpy`s between eight walks (`TransposeBytesWalks`). Each point
between two steps knows which frame bytes are which bytes of the rows (`Pt`, `Holds`): a walk carries it by the bytes
it moves (`holds_walk`, from `region_moved`), a `memcpy` by the bytes it copies (`holds_copy`, from
`memByte_of_bytesOf`). One lemma takes a walk and its `memcpy` (`seg`); the entry (`entry`) and the last walk with the
return (`final`) are their own. The frame is 4224 bytes from `F`, 32 bytes below the stack aligned down to 32 bytes;
the saves and the return address are the caller's frame words (`CallFrame`).
-/

namespace X86.Pilot.TransposeBytes

open X86.Sym X86.Code.F.X86_transpose_bytes_83be3869 X86.Pilot.VecBytes

@[expose] public section

/-- The rows and the output. -/
def rowsOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- The saves' area, the frame, the stack the function may use. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def F (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 4224
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 4304

section
variable [XHostV]

/-- The tables' places. -/
def T1 : BitVec 64 := (Labels.label L1).toBitVec
def T2 : BitVec 64 := (Labels.label L2).toBitVec

/-- The precondition: the rows, the output and 4304 bytes of stack below the return address data memory, not wrapping,
the stack apart from both; the strides' table (32-byte aligned) and the bit-reversal matrix at their labels, apart from
the stack and each other; DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : 4304 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) 4312
  wNw : NoWrap (W m) 4312
  rMap : Mapped m.dmem (rowsOf m) 1024
  rNw : NoWrap (rowsOf m) 1024
  oMap : Mapped m.dmem (outOf m) 1024
  oNw : NoWrap (outOf m) 1024
  rW : Apart (rowsOf m) 1024 (W m) 4312
  oW : Apart (outOf m) 1024 (W m) 4312
  t1At : BytesAt m.dmem T1 t1Bytes
  t1Nw : NoWrap T1 32
  t1Al : T1.toNat % 32 = 0
  t1W : Apart T1 32 (W m) 4312
  t2At : BytesAt m.dmem T2 t2Bytes
  t2Nw : NoWrap T2 8
  t2W : Apart T2 8 (W m) 4312
  t12 : Apart T1 32 T2 8
  df : m.df = false

end

/-- The postcondition: byte `b` of column `n` is byte `n` of row `b`; every byte but the output's and the stack's below
the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ n < 64, ∀ b < 16, VecBytes.memByte m'.dmem (outOf m + BitVec.ofNat 64 (16 * n + b)) =
    VecBytes.memByte m.dmem (rowsOf m + BitVec.ofNat 64 (64 * b + n))) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 1024 p ∨ InRange (W m) 4304 p) ∧ Saved m m'

/-! ## Places -/

theorem geo0 [XHostV] {m : MachineData} (hpre : Pre m) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (F m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 4224 ∧
      (W m).toNat = (rspOf m).toNat - 4304 := by
  have h := hpre.sp
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold F
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

/-- The frame inside the stack, below the saves' area, 32-byte aligned. -/
theorem geo [XHostV] {m : MachineData} (hpre : Pre m) :
    (W m).toNat ≤ (F m).toNat ∧ (F m).toNat + 4224 ≤ (SA m).toNat ∧ (SA m).toNat + 56 = (W m).toNat + 4312 ∧
      (F m).toNat % 32 = 0 ∧ (W m).toNat + 4312 ≤ 2 ^ 64 ∧ (SA m).toNat + 48 = (rspOf m).toNat := by
  obtain ⟨hs, hf, hw⟩ := geo0 hpre
  have h := hpre.sp
  have hn := hpre.wNw
  unfold NoWrap at hn
  omega

theorem fF [XHostV] {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 4224) :
    (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := by
  obtain ⟨-, h2, h3, -, h5, -⟩ := geo hpre
  exact toNat_add_ofNat _ _ (by omega)

theorem sF [XHostV] {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 56) :
    (SA m + BitVec.ofNat 64 o).toNat = (SA m).toNat + o := by
  obtain ⟨-, -, h3, -, h5, -⟩ := geo hpre
  exact toNat_add_ofNat _ _ (by omega)

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

/-! ## What a point knows -/

/-- Each frame byte `M` names is that byte of the rows. -/
def Holds (m0 : MachineData) (M : Nat → Option Nat) (d : DataMem) : Prop :=
  ∀ o < 4224, ∀ j, M o = some j →
    VecBytes.memByte d (F m0 + BitVec.ofNat 64 o) = VecBytes.memByte m0.dmem (rowsOf m0 + BitVec.ofNat 64 j)

/-- The saves and the return address, at their offsets from `SA`. -/
def ws (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(0, m0.regs.get64 .rbx), (8, m0.regs.get64 .r12), (16, m0.regs.get64 .r13), (24, m0.regs.get64 .r14),
    (32, m0.regs.get64 .r15), (40, m0.regs.get64 .rbp), (48, word m0.dmem (rspOf m0))]

theorem ws_off (m0 : MachineData) : ∀ p ∈ ws m0, p.1 ≤ 48 := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Region 0 alone, where a point's register values are read. -/
abbrev E0 (m0 : MachineData) : Env := Env.ofMachine m0 [(F m0, 4224)]

section
variable [XHostV]

/-- A walk's environment: the frame and both tables. -/
abbrev EM (m0 d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(F m0, 4224), (T1, 32), (T2, 8)] (fun _ => 0) ret

/-- **A point between steps**: the registers `ks`, RBP at the saves, the caller's frame words, the saved output
pointer, the bytes `M` names, nothing written but the frame and the saves. -/
structure Pt (m0 : MachineData) (ks : List (Reg64 × Sym)) (M : Nat → Option Nat) (d : MachineData) : Prop where
  regs : ∀ p ∈ ks, simple p.2 = true ∧ d.regs.get64 p.1 = p.2.eval (E0 m0)
  rbp : d.regs.get64 .rbp = SA m0 + BitVec.ofNat 64 40
  cf : CallFrame m0 (SA m0) (ws m0) d
  outp : word d.dmem (F m0 + BitVec.ofNat 64 88) = outOf m0
  bytes : Holds m0 M d.dmem
  frame : SameOutside m0.dmem d.dmem (fun p => InRange (F m0) 4224 p ∨ InRange (SA m0) 48 p)

end

theorem simple_eval [Labels] {s : Sym} (hs : simple s = true) {E E' : Env} (h : E.base 0 = E'.base 0) :
    s.eval E = s.eval E' := by
  cases s <;> simp only [simple, Bool.false_eq_true] at hs
  case ptr r o =>
    rw [beq_iff_eq] at hs
    subst hs
    show E.base 0 + _ = E'.base 0 + _
    rw [h]
  case lit n => rfl

theorem allOf_of {α : Type} {P : α → Prop} {l : List α} (h : ∀ a ∈ l, P a) : AllOf P l := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem src1_spec {S : SState} {o o' : Nat} (h : src1 S o = some o') :
    ∀ t < 8, symBit 40 (loadSym S.mem 0 o 1) t = some ⟨false, [.bit 0 o' t]⟩ := by
  intro t ht
  unfold src1 at h
  split at h
  · split at h
    · rename_i hall
      cases h
      exact beq_iff_eq.mp (List.all_eq_true.mp hall t (List.mem_range.mpr ht))
    · cases h
  · cases h

section
variable [XHostV]

/-- A byte apart from the stack is not in the frame nor the saves. -/
theorem out_frame {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hA : Apart a n (W m) 4312)
    (hnw : NoWrap a n) {i : Nat} (hi : i < n) :
    ¬(InRange (F m) 4224 (a + BitVec.ofNat 64 i) ∨ InRange (SA m) 48 (a + BitVec.ofNat 64 i)) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := geo hpre
  unfold Apart NoWrap at *
  rw [inRange_iff (by omega), inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- The caller's frame words lie past the frame. -/
theorem ws_out {m : MachineData} (hpre : Pre m) : ∀ p ∈ ws m, ∀ j < 8,
    ¬InRange (F m) 4224 (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj
  have hp1 := ws_off m p hp
  obtain ⟨h1, h2, h3, -, h5, -⟩ := geo hpre
  rw [inRange_iff (by omega), ← add_ofNat_add, sF hpre (by omega)]
  omega

/-- The caller's frame words lie apart from a range apart from the stack. -/
theorem ws_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hA : Apart a n (W m) 4312)
    (hnw : NoWrap a n) : ∀ p ∈ ws m, ∀ j < 8, ¬InRange a n (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj
  have hp1 := ws_off m p hp
  obtain ⟨h1, h2, h3, -, h5, -⟩ := geo hpre
  unfold Apart NoWrap at *
  rw [inRange_iff hnw, ← add_ofNat_add, sF hpre (by omega)]
  omega

theorem t1_mapped {m : MachineData} (hpre : Pre m) : Mapped m.dmem T1 32 := fun i hi => by
  rw [hpre.t1At i (by rw [t1Bytes_length]; exact hi)]
  rfl

theorem t2_mapped {m : MachineData} (hpre : Pre m) : Mapped m.dmem T2 8 := fun i hi => by
  rw [hpre.t2At i (by rw [t2Bytes_length]; exact hi)]
  rfl

theorem f_mapped {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (F m) 4224 ∧ NoWrap (F m) 4224 := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := geo hpre
  exact part_ok hpre.wMap hpre.wNw hk h1 (by omega)

theorem s_mapped {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := geo hpre
  exact part_ok hpre.wMap hpre.wNw hk (by omega) (by omega)

/-- A walk's environment is well formed. -/
theorem wf_EM {m0 d : MachineData} (hpre : Pre m0) (hk : Kept m0.dmem d.dmem) (ret : BitVec 64) :
    (EM m0 d ret).WF := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := geo hpre
  have hF := f_mapped hpre hk
  have hT1 := (t1_mapped hpre).of_kept hk
  have hT2 := (t2_mapped hpre).of_kept hk
  have a1 := hpre.t1W
  have a2 := hpre.t2W
  have a12 := hpre.t12
  have n1 := hpre.t1Nw
  have n2 := hpre.t2Nw
  unfold Apart at a1 a2 a12
  unfold NoWrap at n1 n2
  refine Env.wf_of ⟨hF, ⟨hT1, hpre.t1Nw⟩, ⟨hT2, hpre.t2Nw⟩, trivial⟩ (by pairwise_apart)

/-- A walk's start: the frame aligned, the tables known. -/
theorem match_SM {m0 d : MachineData} {ret : BitVec 64} {ks : List (Reg64 × Sym)} (hpre : Pre m0)
    (hf : SameOutside m0.dmem d.dmem (fun p => InRange (F m0) 4224 p ∨ InRange (SA m0) 48 p))
    (hks : ∀ p ∈ ks, simple p.2 = true ∧ d.regs.get64 p.1 = p.2.eval (E0 m0)) :
    Match (EM m0 d ret) (SM ks) d := by
  have h0 : Match (EM m0 d ret) (init [4224, 32, 8] ks [(L1, 1), (L2, 2)]) d :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      (allOf_of fun p hp => (hks p hp).2.trans (simple_eval (hks p hp).1 rfl)) ⟨rfl, rfl, trivial⟩ trivial trivial
  have hal := (geo hpre).2.2.2.1
  refine (((h0.withAlign (r := 0) (k := 5) ?_).withAlign (r := 1) (k := 5) ?_).withKnownTable (r := 1) ?_
    k1_ok).withKnownTable (r := 2) ?_ k2_ok
  · show (F m0).toNat % 32 = 0
    exact hal
  · show T1.toNat % 32 = 0
    exact hpre.t1Al
  · intro i hi
    show d.dmem.get? (T1 + BitVec.ofNat 64 i) = _
    rw [hf _ (out_frame hpre hpre.t1W hpre.t1Nw (by rw [t1Bytes_length] at hi; exact hi))]
    exact hpre.t1At i hi
  · intro i hi
    show d.dmem.get? (T2 + BitVec.ofNat 64 i) = _
    rw [hf _ (out_frame hpre hpre.t2W hpre.t2Nw (by rw [t2Bytes_length] at hi; exact hi))]
    exact hpre.t2At i hi

end

/-! ## Carrying the bytes -/

/-- **Through a walk**: each byte `M'` names the walk moved from one `M` names. -/
theorem holds_walk [Labels] {m0 d d' : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {M M' : Nat → Option Nat} (hR : R[0]? = some (F m0, 4224))
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S d') (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hr : S.regions[0]? = some 4224) (hok : walkR S M M' 0 4224 = true) (hH : Holds m0 M d.dmem) :
    Holds m0 M' d'.dmem := by
  intro o ho j hj
  have h := List.all_eq_true.mp hok o (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)
  rw [hj] at h
  dsimp only at h
  split at h
  · rename_i o' hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hmv := region_moved hm hwf hr ho (src1_spec hs)
    rw [Env.base_eq hR] at hmv
    exact hmv.trans (hH o' h.1 j h.2)
  · exact absurd h Bool.false_ne_true

/-- **Through `memcpy(F + a, F + b, n)`**: each byte `M'` names it copied from one `M` names, or kept. -/
theorem holds_copy {m0 : MachineData} {d d' : DataMem} {a b n : Nat} {M M' : Nat → Option Nat}
    (hb : bytesOf d' (F m0 + BitVec.ofNat 64 a) n = bytesOf d (F m0 + BitVec.ofNat 64 b) n)
    (hf : SameOutside d d'
      (fun p => InRange (F m0 + BitVec.ofNat 64 a) n p ∨ InRange (F m0 + BitVec.ofNat 64 16) 40 p))
    (hnw : (F m0).toNat + 4224 ≤ 2 ^ 64) (hab : a + n ≤ 4224) (hbn : b + n ≤ 4224)
    (hok : copyOk a b n M M' = true) (hH : Holds m0 M d) : Holds m0 M' d' := by
  intro o ho j hj
  have h := List.all_eq_true.mp hok o (List.mem_range.mpr ho)
  rw [hj] at h
  dsimp only at h
  split at h
  · rename_i hin
    have e1 : F m0 + BitVec.ofNat 64 o = F m0 + BitVec.ofNat 64 a + BitVec.ofNat 64 (o - a) := by
      rw [← add_ofNat_add, show a + (o - a) = o by omega]
    have e2 : F m0 + BitVec.ofNat 64 b + BitVec.ofNat 64 (o - a) = F m0 + BitVec.ofNat 64 (o - a + b) := by
      rw [← add_ofNat_add, show b + (o - a) = o - a + b by omega]
    rw [e1, memByte_of_bytesOf hb (by omega), e2]
    exact hH _ (by omega) j (beq_iff_eq.mp h)
  · rename_i hin
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hnot : ¬(InRange (F m0 + BitVec.ofNat 64 a) n (F m0 + BitVec.ofNat 64 o) ∨
        InRange (F m0 + BitVec.ofNat 64 16) 40 (F m0 + BitVec.ofNat 64 o)) := by
      rw [inRange_add_iff (by omega), inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have he : VecBytes.memByte d' (F m0 + BitVec.ofNat 64 o) = VecBytes.memByte d (F m0 + BitVec.ofNat 64 o) := by
      unfold VecBytes.memByte
      rw [hf _ hnot]
    rw [he]
    exact hH o ho j h.2

/-! ## The steps -/

section
variable [XHostV]

/-- A range apart from the stack is apart from the frame. -/
theorem f_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hA : Apart a n (W m) 4312) :
    Apart (F m) 4224 a n := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := geo hpre
  unfold Apart at *
  omega

/-- The frame and the saves lie in the stack below the return address. -/
theorem inW {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : InRange (F m) 4224 p ∨ InRange (SA m) 48 p) :
    InRange (W m) 4304 p := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := geo hpre
  rw [inRange_iff (by omega)]
  rcases h with h | h
  · rw [inRange_iff (by omega)] at h
    omega
  · rw [inRange_iff (by omega)] at h
    omega

/-- The saved output pointer lies outside a frame window `[a, a + n)` and the red zone. -/
theorem out88 {m : MachineData} (hpre : Pre m) {a n : Nat} (han : a + n ≤ 4224) (h88 : a + n ≤ 88 ∨ 96 ≤ a) :
    ∀ i < 8, ¬(InRange (F m + BitVec.ofNat 64 a) n (F m + BitVec.ofNat 64 88 + BitVec.ofNat 64 i) ∨
      InRange (F m + BitVec.ofNat 64 16) 40 (F m + BitVec.ofNat 64 88 + BitVec.ofNat 64 i)) := by
  intro i hi
  obtain ⟨h1, h2, h3, -, h5, -⟩ := geo hpre
  rw [inRange_add_iff (by omega), inRange_add_iff (by omega), ← add_ofNat_add, fF hpre (by omega)]
  omega

omit [XHostV] in
/-- RSP at a call from the frame, and the red zone of the callee. -/
theorem zone_eq {d : MachineData} {m : MachineData} (h : rspOf d = F m + BitVec.ofNat 64 56) :
    Memcpy.zone d = F m + BitVec.ofNat 64 16 := by
  unfold Memcpy.zone
  rw [h, show F m + BitVec.ofNat 64 56 = F m + BitVec.ofNat 64 16 + BitVec.ofNat 64 40 from add_ofNat_add _ 16 40,
    BitVec.add_sub_cancel]

/-- **A walk and its `memcpy(F + a, F + b, n)`**, from one point to the next. -/
theorem seg {k i j a b n : Nat} {cs cs' : List (Reg64 × Sym)} {M M' M'' : Nat → Option Nat} {m0 : MachineData}
    (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) (hpre : Pre m0)
    (hok : segOk (run code jumps [] i (SM (ks64 cs))) j a b n cs' M' M'' = true)
    (hw : wPart (run code jumps [] i (SM (ks64 cs))) M M' 0 4224 = true)
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + i)) (hP : Pt m0 (ks64 cs) M st.data) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + j) ∧ Pt m0 (ks64 cs') M'' st'.data) st := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo hpre
  unfold segOk at hok
  split at hok
  next lf hlf =>
    rw [hlf] at hw
    simp only [wPart] at hw
    ok_split hok with hstop hdi hsi hdx hsp hbp hcs h88 hww hrg hd1 hd2 hcp
    obtain ⟨ha64, hb64, han, hbn, hn0⟩ := of_decide_eq_true hd1
    obtain ⟨hab, ha88⟩ := of_decide_eq_true hd2
    have hk0 := hP.cf.kept
    have hwf := wf_EM hpre hk0 (Host.addrOf (k + j)).toBitVec
    have hm : Match (EM m0 st.data (Host.addrOf (k + j)).toBitVec) (SM (ks64 cs)) st.data :=
      match_SM hpre hP.frame hP.regs
    refine walk_then hp hlf hwf ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; rfl, trivial⟩ hpc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    rw [hstop] at hpc1
    have hr0 : lf.S.regions[0]? = some 4224 := by rw [hrg]; rfl
    have hF0 := f_mapped hpre hk0
    have hby1 := holds_walk (R := [(F m0, 4224), (T1, 32), (T2, 8)]) rfl hm1 hwf hr0 hw hP.bytes
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m0) 4224) := by
      have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 4224) (lo := 0) (hi := 4224) rfl hF0.2 (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf1 : CallFrame m0 (SA m0) (ws m0) st1.data := hP.cf.keep hf1 (ws_out hpre) hm1.df (hm1.kept hwf)
    have hF1 := f_mapped hpre hcf1.kept
    have hout1 : word st1.data.dmem (F m0 + BitVec.ofNat 64 88) = outOf m0 := by
      rw [hm1.word hwf (r := 0) (o := 88) (sz := 4224) hr0 rfl (by decide), h88]
      exact (load_eq (r := 0) rfl hF0.1 (by decide)).trans hP.outp
    have hdst : Memcpy.dst st1.data = F m0 + BitVec.ofNat 64 a := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl a)
    have hsrc : Memcpy.src st1.data = F m0 + BitVec.ofNat 64 b := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl b)
    have hlen : Memcpy.len st1.data = n := by
      show (st1.data.regs.get64 .rdx).toNat = n
      rw [hm1.regs .rdx _ hdx]
      show (BitVec.ofNat 64 n).toNat = n
      rw [BitVec.toNat_ofNat]
      omega
    have hrsp : rspOf st1.data = F m0 + BitVec.ofNat 64 56 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 56)
    have hzone := zone_eq hrsp
    have hdP := frame_part hF1.1 hF1.2 (Kept.refl _) han hn0
    have hsP := frame_part hF1.1 hF1.2 (Kept.refl _) hbn hn0
    have hzP := frame_part hF1.1 hF1.2 (Kept.refl _) (o := 16) (n := 48) (by decide) (by decide)
    have hpreM : Memcpy.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf1.df.trans hpre.df⟩ <;>
        simp only [hdst, hsrc, hlen, hzone, hrsp]
      · exact hdP.1
      · exact hdP.2
      · exact hsP.1
      · exact hsP.2
      · exact frame_apart hF1.2 han hbn hn0 hn0 hab
      · exact hzP.1
      · exact hzP.2
      · exact frame_apart hF1.2 han (by decide) hn0 (by decide) (.inr (by omega))
      · exact frame_apart hF1.2 hbn (by decide) hn0 (by decide) (.inr (by omega))
      · rw [fF hpre (by decide)]
        omega
    refine CallFrame.step hcf1 hpc1 hmc hpreM
      (X := fun p => InRange (F m0 + BitVec.ofNat 64 a) n p ∨ InRange (F m0 + BitVec.ofNat 64 16) 40 p)
      (fun d' hq => ⟨by have h := hq.2.2.1; rw [hdst, hlen, hzone] at h; exact h, hq.2.2.2⟩)
      (fun p hp j' hj' h => ws_out hpre p hp j' hj'
        (h.elim (fun h => h.widen han hF0.2 hn0) (fun h => h.widen (by decide) hF0.2 (by decide))))
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨hpc2, ?_⟩
    obtain ⟨hq1, -, hq3, -⟩ := hq
    rw [hdst, hlen, hsrc] at hq1
    rw [hdst, hlen, hzone] at hq3
    refine ⟨fun p hp => ?_, (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ hbp).trans hP.rbp), hcf2,
      (hq3.word (out88 hpre han ha88)).trans hout1, holds_copy hq1 hq3 (by omega) han hbn hcp hby1,
      ((hP.frame.trans hf1).trans hq3).mono fun p h => ?_⟩
    · simp only [ks64, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨rfl, (rsp_back hrsp hsp2).trans (eval_ptr rfl 64).symm⟩
      · have hc := List.all_eq_true.mp hcs p hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hcs1, hreg⟩, hsim⟩ := hc
        exact ⟨hsim, (hcs2 p.1 hcs1).trans ((hm1.regs p.1 _ hreg).trans (simple_eval hsim rfl))⟩
    · rcases h with ((h | h) | h) | h | h
      · exact .inl h
      · exact .inr h
      · exact .inl h
      · exact .inl (h.widen han hF0.2 hn0)
      · exact .inl (h.widen (by decide) hF0.2 (by decide))
  next => exact absurd hok Bool.false_ne_true

/-- **The entry**: the pushes, the output pointer saved, the rows copied into the frame. -/
theorem entry {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m0 : MachineData} (hpre : Pre m0) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 16) ∧ Pt m0 (ks64 []) rowsM st.data)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo hpre
  obtain ⟨n1, n2, n3⟩ := geo0 hpre
  have hS := s_mapped hpre (Kept.refl m0.dmem)
  let ES := Env.ofMachine m0 [(SA m0, 56)] (fun _ => 0) 0
  have hwfS : ES.WF := Env.wf_of ⟨hS, trivial⟩ (List.pairwise_singleton _ _)
  have hmS : Match ES SE m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m0)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hdi1 hsi1 hsv1 hww1 hrg1
  refine walk_then hp wE hwfS (by walk_ret) rfl hmS ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m0.dmem st1.data.dmem (InRange (SA m0) 48) := by
    have h := hm1.sameOutside_range hwfS hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hS.2.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m0.dmem st1.data.dmem := hm1.kept hwfS
  have hw6 : ∀ i < 6, word st1.data.dmem (SA m0 + BitVec.ofNat 64 (8 * i)) =
      m0.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi => by
    rw [hm1.word hwfS (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp only [List.mem_cons, List.not_mem_nil]; omega))]
    rfl
  have hret : word st1.data.dmem (SA m0 + BitVec.ofNat 64 48) = word m0.dmem (rspOf m0) := by
    rw [hf1.word fun i hi h => by rw [inRange_iff (by omega), ← add_ofNat_add, sF hpre (by omega)] at h; omega, sa48]
  have hcf1 : CallFrame m0 (SA m0) (ws m0) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw6 0 (by decide)
    · exact hw6 1 (by decide)
    · exact hw6 2 (by decide)
    · exact hw6 3 (by decide)
    · exact hw6 4 (by decide)
    · exact hw6 5 (by decide)
    · exact hret
  have hrsp1 : rspOf st1.data = F m0 + BitVec.ofNat 64 160 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval ES) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 4064) = _
    rw [show (Sym.ptr 0 0).eval ES = SA m0 from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    have hlt := (rspOf m0).isLt
    have hsp := hpre.sp
    rw [BitVec.toNat_sub, and_m32, fF hpre (by decide), n2, n1, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  have hrbp1 : st1.data.regs.get64 .rbp = SA m0 + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have hf1' : SameOutside m0.dmem st1.data.dmem (fun p => InRange (F m0) 4224 p ∨ InRange (SA m0) 48 p) :=
    hf1.mono fun _ h => .inr h
  have hwfA := wf_EM hpre hk1 (Host.addrOf (k + 16)).toBitVec
  have hmA : Match (EM m0 st1.data (Host.addrOf (k + 16)).toBitVec) (SM [(.rsp, .ptr 0 160)]) st1.data :=
    match_SM hpre hf1' fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, hrsp1.trans (eval_ptr rfl 160).symm⟩
  have hA := wA_ok
  unfold aOk at hA
  split at hA
  next lf hlf =>
    ok_split hA with hstop hdi hsi hdx hsp hbp h88 hww hrg
    refine walk_then hp hlf hwfA ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; rfl, trivial⟩ hpc1 hmA
      ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
    rw [hstop] at hpc2
    have hr0 : lf.S.regions[0]? = some 4224 := by rw [hrg]; rfl
    have hF1 := f_mapped hpre hk1
    have hf2 : SameOutside st1.data.dmem st2.data.dmem (InRange (F m0) 4224) := by
      have h := hm2.sameOutside_range hwfA hww (r := 0) (sz := 4224) (lo := 0) (hi := 4224) rfl hF1.2 (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf2 : CallFrame m0 (SA m0) (ws m0) st2.data := hcf1.keep hf2 (ws_out hpre) hm2.df (hm2.kept hwfA)
    have hF2 := f_mapped hpre hcf2.kept
    have hout2 : word st2.data.dmem (F m0 + BitVec.ofNat 64 88) = outOf m0 := by
      rw [hm2.word hwfA (r := 0) (o := 88) (sz := 4224) hr0 rfl (by decide), h88]
      exact hm1.regs .rdi _ hdi1
    have hrows : ∀ q < 1024, VecBytes.memByte st2.data.dmem (rowsOf m0 + BitVec.ofNat 64 q) =
        VecBytes.memByte m0.dmem (rowsOf m0 + BitVec.ofNat 64 q) := fun q hq => by
      have hn := out_frame hpre hpre.rW hpre.rNw hq
      unfold VecBytes.memByte
      rw [hf2 _ fun h => hn (.inl h), hf1 _ fun h => hn (.inr h)]
    have hdst : Memcpy.dst st2.data = F m0 + BitVec.ofNat 64 1632 := (hm2.regs .rdi _ hdi).trans (eval_ptr rfl 1632)
    have hsrc : Memcpy.src st2.data = rowsOf m0 := (hm2.regs .rsi _ hsi).trans (hm1.regs .rsi _ hsi1)
    have hlen : Memcpy.len st2.data = 1024 := by
      show (st2.data.regs.get64 .rdx).toNat = 1024
      rw [hm2.regs .rdx _ hdx]
      rfl
    have hrsp : rspOf st2.data = F m0 + BitVec.ofNat 64 56 := (hm2.regs .rsp _ hsp).trans (eval_ptr rfl 56)
    have hzone := zone_eq hrsp
    have hdP := frame_part hF2.1 hF2.2 (Kept.refl _) (o := 1632) (n := 1024) (by decide) (by decide)
    have hzP := frame_part hF2.1 hF2.2 (Kept.refl _) (o := 16) (n := 48) (by decide) (by decide)
    have hfr := f_apart hpre hpre.rW
    have hpreM : Memcpy.Pre st2.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf2.df.trans hpre.df⟩ <;>
        simp only [hdst, hsrc, hlen, hzone, hrsp]
      · exact hdP.1
      · exact hdP.2
      · exact hpre.rMap.of_kept hcf2.kept
      · exact hpre.rNw
      · exact frame_apart_out hfr hF2.2 (by decide) (by decide)
      · exact hzP.1
      · exact hzP.2
      · exact frame_apart hF2.2 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
      · exact (frame_apart_out hfr hF2.2 (by decide) (by decide)).symm
      · rw [fF hpre (by decide)]
        omega
    refine CallFrame.step hcf2 hpc2 hmc hpreM
      (X := fun p => InRange (F m0 + BitVec.ofNat 64 1632) 1024 p ∨ InRange (F m0 + BitVec.ofNat 64 16) 40 p)
      (fun d' hq => ⟨by have h := hq.2.2.1; rw [hdst, hlen, hzone] at h; exact h, hq.2.2.2⟩)
      (fun p hp j' hj' h => ws_out hpre p hp j' hj'
        (h.elim (fun h => h.widen (by decide) hF1.2 (by decide)) (fun h => h.widen (by decide) hF1.2 (by decide))))
      fun st3 hpc3 hsp3 hq hcf3 hcs3 => .done _ ⟨hpc3, ?_⟩
    obtain ⟨hq1, -, hq3, -⟩ := hq
    rw [hdst, hlen, hsrc] at hq1
    rw [hdst, hlen, hzone] at hq3
    refine ⟨fun p hp => ?_, (hcs3 .rbp rfl).trans ((hm2.regs .rbp _ hbp).trans hrbp1), hcf3,
      (hq3.word (out88 hpre (by decide) (by decide))).trans hout2, fun o ho j hj => ?_,
      ((hf1'.trans hf2).trans hq3).mono fun p h => ?_⟩
    · simp only [ks64, List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, (rsp_back hrsp hsp3).trans (eval_ptr rfl 64).symm⟩
    · unfold rowsM at hj
      split at hj
      · rename_i hin
        obtain rfl : o - 1632 = j := Option.some.inj hj
        rw [show F m0 + BitVec.ofNat 64 o = F m0 + BitVec.ofNat 64 1632 + BitVec.ofNat 64 (o - 1632) by
          rw [← add_ofNat_add, show 1632 + (o - 1632) = o by omega], memByte_of_bytesOf hq1 (by omega)]
        exact hrows _ (by omega)
      · cases hj
    · rcases h with ((h | h) | h) | h | h
      · exact .inl h
      · exact .inr h
      · exact .inl h
      · exact .inl (h.widen (by decide) hF1.2 (by decide))
      · exact .inl (h.widen (by decide) hF1.2 (by decide))
  next => exact absurd hA Bool.false_ne_true

/-- **The last walk, its `memcpy` to the output and the return.** -/
theorem final {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m0 : MachineData} (hpre : Pre m0) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 47))
    (hP : Pt m0 (ks64 (ksT 1)) (pre47 1) st.data) :
    Eventually (stepX) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Post m0 st'.data)
      st := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo hpre
  have hok := wF_ok
  have hw := wF_w
  unfold fOk at hok
  split at hok
  next lf hlf =>
    rw [hlf] at hw
    simp only [wPart] at hw
    ok_split hok with hstop hdi hsi hdx hsp hbp hww hrg
    have hk0 := hP.cf.kept
    have hwf := wf_EM hpre hk0 (Host.addrOf (k + 160)).toBitVec
    have hm : Match (EM m0 st.data (Host.addrOf (k + 160)).toBitVec) (SM (ks64 (ksT 1))) st.data :=
      match_SM hpre hP.frame hP.regs
    refine walk_then hp hlf hwf ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; rfl, trivial⟩ hpc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    rw [hstop] at hpc1
    have hr0 : lf.S.regions[0]? = some 4224 := by rw [hrg]; rfl
    have hF0 := f_mapped hpre hk0
    have hby1 := holds_walk (R := [(F m0, 4224), (T1, 32), (T2, 8)]) rfl hm1 hwf hr0 hw hP.bytes
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m0) 4224) := by
      have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 4224) (lo := 0) (hi := 4224) rfl hF0.2 (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf1 : CallFrame m0 (SA m0) (ws m0) st1.data := hP.cf.keep hf1 (ws_out hpre) hm1.df (hm1.kept hwf)
    have hF1 := f_mapped hpre hcf1.kept
    have hdst : Memcpy.dst st1.data = outOf m0 :=
      (hm1.regs .rdi _ hdi).trans ((load_eq (r := 0) rfl hF0.1 (by decide)).trans hP.outp)
    have hsrc : Memcpy.src st1.data = F m0 + BitVec.ofNat 64 3168 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 3168)
    have hlen : Memcpy.len st1.data = 1024 := by
      show (st1.data.regs.get64 .rdx).toNat = 1024
      rw [hm1.regs .rdx _ hdx]
      rfl
    have hrsp : rspOf st1.data = F m0 + BitVec.ofNat 64 56 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 56)
    have hzone := zone_eq hrsp
    have hsP := frame_part hF1.1 hF1.2 (Kept.refl _) (o := 3168) (n := 1024) (by decide) (by decide)
    have hzP := frame_part hF1.1 hF1.2 (Kept.refl _) (o := 16) (n := 48) (by decide) (by decide)
    have hfo := f_apart hpre hpre.oW
    have hpreM : Memcpy.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf1.df.trans hpre.df⟩ <;>
        simp only [hdst, hsrc, hlen, hzone, hrsp]
      · exact hpre.oMap.of_kept hcf1.kept
      · exact hpre.oNw
      · exact hsP.1
      · exact hsP.2
      · exact (frame_apart_out hfo hF1.2 (by decide) (by decide)).symm
      · exact hzP.1
      · exact hzP.2
      · exact (frame_apart_out hfo hF1.2 (by decide) (by decide)).symm
      · exact frame_apart hF1.2 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
      · rw [fF hpre (by decide)]
        omega
    refine CallFrame.step hcf1 hpc1 hmc hpreM
      (X := fun p => InRange (outOf m0) 1024 p ∨ InRange (F m0 + BitVec.ofNat 64 16) 40 p)
      (fun d' hq => ⟨by have h := hq.2.2.1; rw [hdst, hlen, hzone] at h; exact h, hq.2.2.2⟩)
      (fun p hp j' hj' h => h.elim (ws_apart hpre hpre.oW hpre.oNw p hp j' hj')
        (fun h => ws_out hpre p hp j' hj' (h.widen (by decide) hF0.2 (by decide))))
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
    obtain ⟨hq1, -, hq3, -⟩ := hq
    rw [hdst, hlen, hsrc] at hq1
    rw [hdst, hlen, hzone] at hq3
    have hS2 := s_mapped hpre hcf2.kept
    let ESX := Env.ofMachine st2.data [(SA m0, 56)] (fun _ => 0) 0
    have hwfX : ESX.WF := Env.wf_of ⟨hS2, trivial⟩ (List.pairwise_singleton _ _)
    have hrbp2 : st2.data.regs.get64 .rbp = SA m0 + BitVec.ofNat 64 40 :=
      (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ hbp).trans hP.rbp)
    have hmX : Match ESX SX st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrbp2.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    ok_split wX_ok with hspX hpo hmem hrgX
    refine walk_then hp wX hwfX (by walk_ret) hpc2 hmX ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hd : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwfX hmem
    refine ⟨exit_ret rfl hS2.1 (by decide) (hcf2.word_at (o := 48) (by simp [ws])) hpc3,
      exit_rsp hm3 rfl hspX (by rw [← sa48 m0, BitVec.add_assoc]; rfl), fun n hn b hb => ?_, ?_,
      exit_saved hm3 rfl hS2.1 hpo (fun p hp => ?_)
        (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hcf2.kept,
      hm3.df.trans hcf2.df⟩
    · rw [hd, memByte_of_bytesOf hq1 (by omega), ← add_ofNat_add]
      exact hby1 _ (by omega) _ (stage_ok n hn b hb)
    · rw [hd]
      refine ((hP.frame.trans hf1).trans hq3).mono fun p h => ?_
      rcases h with ((h | h) | h) | h | h
      · exact .inr (inW hpre (.inl h))
      · exact .inr (inW hpre (.inr h))
      · exact .inr (inW hpre (.inl h))
      · exact .inl h
      · exact .inr (inW hpre (.inl (h.widen (by decide) hF0.2 (by decide))))
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
  next => exact absurd hok Bool.false_ne_true

/-- **The contract**: placed anywhere, with `memcpy`'s, `transpose_bytes` writes byte `n` of row `b` as byte `b` of
output column `n`. -/
theorem spec {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hmc hpre) fun s1 ⟨h1, P1⟩ => ?_
  refine Eventually.bind (seg hp hmc hpre wB_ok wB_w s1 h1 P1) fun s2 ⟨h2, P2⟩ => ?_
  refine Eventually.bind (seg hp hmc hpre wC_ok wC_w s2 h2 P2) fun s3 ⟨h3, P3⟩ => ?_
  refine Eventually.bind (seg hp hmc hpre wD_ok wD_w s3 h3 P3) fun s4 ⟨h4, P4⟩ => ?_
  refine Eventually.bind (seg hp hmc hpre wT0_ok wT0_w s4 h4 P4) fun s5 ⟨h5, P5⟩ => ?_
  refine Eventually.bind (seg hp hmc hpre wK_ok wK_w s5 h5 P5) fun s6 ⟨h6, P6⟩ => ?_
  refine Eventually.bind (seg hp hmc hpre wT1_ok wT1_w s6 h6 P6) fun s7 ⟨h7, P7⟩ => ?_
  exact final hp hmc hpre s7 h7 P7

end

end

end X86.Pilot.TransposeBytes
