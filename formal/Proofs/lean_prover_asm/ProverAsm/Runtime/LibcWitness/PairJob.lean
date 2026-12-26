module

public import ProverAsm.Runtime.LibcWitness.Host
public import ProverAsm.Runtime.LibcWitness.Steps

/-!
# The job of the test with two workers, on the machine

`pairCode` and its closure `initCode` between two ends of segments, each step with its accesses confined: `run_pair` from the
claim's entry to `malloc`'s, `run_once` from `malloc`'s return to `Once::call`'s entry, `run_init` from the closure's entry
to `malloc`'s, `run_value` from there to the closure's return, `run_ret` from `Once::call`'s return to the claim's.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

/-- The address of a task's word. -/
theorem index_addr [Kraken.Labels] (regs : Reg64s) (p : Std.Rco Int64) :
    operandAddr .W64 ⟨some (.reg .rdi), some ⟨.rsi, .W64⟩, .int64 0⟩ regs p = regs.get64 .rdi + regs.get64 .rsi * 8#64 := by
  simp [operandAddr, AddrExpr.interp, BitVec.toAddressSize, BitVec.signed, ConstExpr.interp!, BitVec.take, Width.bytes]
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_mul, BitVec.ofInt_toInt]
  rfl

/-- The address `d(b)`. -/
theorem disp_addr [Kraken.Labels] {regs : Reg64s} {b : Reg64} {d : Int64} {a v : BitVec 64} (hb : regs.get64 b = v)
    (h : v + d.toBitVec = a) (p : Std.Rco Int64) : operandAddr .W64 ⟨some (.reg b), none, .int64 d⟩ regs p = a := by
  rw [base_addr, hb, h]

theorem s_neg24 : (-24 : Int64).toBitVec = -24#64 := by decide
theorem s_neg8 : (-8 : Int64).toBitVec = -8#64 := by decide
theorem s_0 : (0 : Int64).toBitVec = 0#64 := by decide
theorem s_8 : (8 : Int64).toBitVec = 8#64 := by decide
theorem s_16 : (16 : Int64).toBitVec = 16#64 := by decide
theorem s_24 : (24 : Int64).toBitVec = 24#64 := by decide
theorem s_32 : (32 : Int64).toBitVec = 32#64 := by decide

/-- `call l`, the pushed slot named. -/
theorem call_at [Host] {Rd Wr : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineData} {k : Nat} {l : Label} {b : BitVec 64}
    (hd : Host.prog[k]? = some (.instr (callI l))) (hb : rspOf s - 8#64 = b) (hm : Mapped s.dmem b 8) (hw : NoWrap b 8)
    (hr : ∀ q, InRange b 8 q → Wr q)
    (h : post ⟨{ s with regs := s.regs.set64 .rsp b, dmem := put s.dmem b (Host.addrOf (k + 1)).toBitVec }, Kraken.label! l⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  subst hb
  exact call_step hd hm hw hr h

section
variable [Host] {k : Nat}

def PairAt (k : Nat) : Prop := ∀ i < 14, Host.prog[k + i]? = pairCode[i]?.map .instr
def InitAt (k : Nat) : Prop := ∀ i < 9, Host.prog[k + i]? = initCode[i]?.map .instr

/-- `malloc`'s entry in the claim's code, from the claim's entry `m0` in the memory `d`. -/
structure AtCall (k : Nat) (m0 : MachineData) (d : DataMem) (m1 : MachineData) : Prop where
  rsp : rspOf m1 = rspOf m0 - 32#64
  rdi : reg m1 .rdi = 64#64
  saved : ∀ g, calleeSaved g = true → m1.regs.get64 g = m0.regs.get64 g
  df : m1.df = m0.df
  same : SameOutside d m1.dmem (InRange (rspOf m0 - 32#64) 32)
  kept : Kept d m1.dmem
  addr : WordAt m1.dmem (rspOf m0 - 24#64) 8 (reg m0 .rdi + reg m0 .rsi * 8#64).toNat
  data : WordAt m1.dmem (rspOf m0 - 16#64) 8 (reg m0 .rdi).toNat
  ret : retOf m1 = Host.addrOf (k + 6)

/-- **From the claim's entry to `malloc`'s.** -/
theorem run_pair (hc : PairAt k) (m0 : MachineData) (d : DataMem) (hsp : 32 ≤ (rspOf m0).toNat)
    (hm : ∀ q, InRange (rspOf m0 - 32#64) 32 q → (d.get? q).isSome) :
    ∃ m1, AtCall k m0 d m1 ∧ ∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop),
      (∀ q, InRange (rspOf m0 - 32#64) 32 q → Wr q) → post ⟨m1, Kraken.label! "malloc"⟩ →
      Eventually (step1In Host.exe Rd Wr) post ⟨{ m0 with dmem := d }, Host.addrOf k⟩ := by
  have hlt := (rspOf m0).isLt
  let r : BitVec 64 := rspOf m0 - 24#64
  let a : BitVec 64 := m0.regs.get64 .rdi + m0.regs.get64 .rsi * 8#64
  have ha : ∀ q, InRange r 8 q → InRange (rspOf m0 - 32#64) 32 q := fun q hq ↦ by
    simp only [r] at hq; unfold InRange at *; bv_omega
  have hb : ∀ q, InRange (r + 8#64) 8 q → InRange (rspOf m0 - 32#64) 32 q := fun q hq ↦ by
    simp only [r] at hq; unfold InRange at *; bv_omega
  have hr : ∀ q, InRange (r - 8#64) 8 q → InRange (rspOf m0 - 32#64) 32 q := fun q hq ↦ by
    simp only [r] at hq; unfold InRange at *; bv_omega
  let r1 := (m0.regs.set64 .rax a).set64 .rsp r
  let d1 := put d r a
  let d2 := put d1 (r + 8#64) (m0.regs.get64 .rdi)
  let r2 := r1.set64 .rdi 64#64
  let d3 := put d2 (r - 8#64) (Host.addrOf (k + 5 + 1)).toBitVec
  refine ⟨{ m0 with regs := r2.set64 .rsp (r - 8#64), dmem := d3 }, ⟨?_, rfl, fun g hg ↦ ?_, rfl, fun q hq ↦ ?_,
    fun q hq ↦ put_kept _ _ _ q (put_kept _ _ _ q (put_kept _ _ _ q hq)), ?_, ?_, ?_⟩, fun Rd Wr post hW h ↦ ?_⟩
  · show rspOf m0 - 24#64 - 8#64 = _
    bv_omega
  · cases g <;> first | rfl | (exact absurd hg (by decide))
  · exact (put_out fun h ↦ hq (hr q h)).trans ((put_out fun h ↦ hq (hb q h)).trans (put_out fun h ↦ hq (ha q h)))
  · refine (put_word d r a).of_agree fun i hi ↦ (put_out fun h ↦ ?_).trans (put_out fun h ↦ ?_) <;>
    · unfold InRange at h; bv_omega
  · rw [show rspOf m0 - 16#64 = r + 8#64 by simp only [r]; bv_omega]
    refine (put_word d1 (r + 8#64) (m0.regs.get64 .rdi)).of_agree fun i hi ↦ put_out fun h ↦ ?_
    unfold InRange at h; bv_omega
  · exact (retOf_word (put_word d2 (r - 8#64) (Host.addrOf (k + 5 + 1)).toBitVec)).trans (Int64.ofBitVec_toBitVec _)
  refine .step _ _ (lea_step (hc 0 (by decide)) (fun p ↦ index_addr _ p) rfl) ?_
  rintro _ rfl
  refine .step _ _ (lea_step (hc 1 (by decide)) (v := r) (disp_addr (v := rspOf m0) rfl (by rw [s_neg24]; exact (BitVec.sub_eq_add_neg _ _).symm)) rfl) ?_
  rintro _ rfl
  refine .step _ _ (store_step (hc 2 (by decide)) (a := r) (disp_addr (v := r) rfl (by rw [s_0, BitVec.add_zero]))
    (fun i hi ↦ hm _ (ha _ (inRange_ofNat hi (by decide)))) ?_ (fun q hq ↦ hW q (ha q hq)) rfl) ?_
  · unfold NoWrap; simp only [r]; bv_omega
  rintro _ rfl
  refine .step _ _ (store_step (hc 3 (by decide)) (a := r + 8#64) (disp_addr (v := r) rfl (by rw [s_8]))
    (fun i hi ↦ put_kept _ _ _ _ (hm _ (hb _ (inRange_ofNat hi (by decide))))) ?_ (fun q hq ↦ hW q (hb q hq)) rfl) ?_
  · unfold NoWrap; simp only [r]; bv_omega
  rintro _ rfl
  refine .step _ _ (movi_step (hc 4 (by decide)) rfl) ?_
  rintro _ rfl
  refine .step _ _ (call_step (hc 5 (by decide)) (fun i hi ↦ put_kept _ _ _ _ (put_kept _ _ _ _ (hm _ (hr _ (inRange_ofNat hi (by decide)))))) ?_
    (fun q hq ↦ hW q (hr q hq)) h) fun _ h ↦ .done _ h
  show (r - 8#64).toNat + 8 ≤ 2 ^ 64
  simp only [r]; bv_omega

/-- `Once::call`'s entry, from `malloc`'s return `m2`; `r` is the claim's entry RSP. -/
structure AtOnce (k : Nat) (r a p : BitVec 64) (m2 m3 : MachineData) : Prop where
  rsp : rspOf m3 = r - 32#64
  rdi : reg m3 .rdi = p + 16#64
  rsi : reg m3 .rsi = p
  rdx : reg m3 .rdx = p + 32#64
  saved : ∀ g, calleeSaved g = true → m3.regs.get64 g = m2.regs.get64 g
  df : m3.df = m2.df
  same : SameOutside m2.dmem m3.dmem fun q ↦ InRange a 8 q ∨ InRange (r - 32#64) 8 q
  kept : Kept m2.dmem m3.dmem
  word : WordAt m3.dmem a 8 (reg m2 .rax).toNat
  ret : retOf m3 = Host.addrOf (k + 12)

/-- **From `malloc`'s return to `Once::call`'s entry**: the pointer goes to the word at `a`. -/
theorem run_once (hc : PairAt k) {m2 : MachineData} {r a p : BitVec 64} (hr : 32 ≤ r.toNat) (hsp : rspOf m2 = r - 24#64)
    (hw : WordAt m2.dmem (r - 24#64) 8 a.toNat) (hp : WordAt m2.dmem (r - 16#64) 8 p.toNat)
    (hma : Mapped m2.dmem a 8) (hwa : NoWrap a 8) (hms : Mapped m2.dmem (r - 32#64) 8)
    (hdis : ∀ q, InRange (r - 32#64) 32 q → ¬ InRange a 8 q) :
    ∃ m3, AtOnce k r a p m2 m3 ∧ ∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop),
      (∀ q, InRange (r - 32#64) 32 q → Rd q ∧ Wr q) → (∀ q, InRange a 8 q → Wr q) → post ⟨m3, Kraken.label! onceCallLabel⟩ →
      Eventually (step1In Host.exe Rd Wr) post ⟨m2, Host.addrOf (k + 6)⟩ := by
  have hlt := r.isLt
  let d1 := put m2.dmem a (reg m2 .rax)
  let r1 := (((m2.regs.set64 .rcx a).set64 .rsi p).set64 .rdi (p + 16#64)).set64 .rdx (p + 32#64)
  let d2 := put d1 (r - 24#64 - 8#64) (Host.addrOf (k + 11 + 1)).toBitVec
  have h24 : ∀ q, InRange (r - 24#64) 8 q → InRange (r - 32#64) 32 q := fun q hq ↦ by unfold InRange at *; bv_omega
  have h16 : ∀ q, InRange (r - 16#64) 8 q → InRange (r - 32#64) 32 q := fun q hq ↦ by unfold InRange at *; bv_omega
  have h32 : ∀ q, InRange (r - 24#64 - 8#64) 8 q → InRange (r - 32#64) 8 q := fun q hq ↦ by unfold InRange at *; bv_omega
  have h32' : ∀ q, InRange (r - 24#64 - 8#64) 8 q → InRange (r - 32#64) 32 q := fun q hq ↦ by unfold InRange at *; bv_omega
  refine ⟨{ m2 with regs := r1.set64 .rsp (r - 24#64 - 8#64), dmem := d2 }, ⟨?_, rfl, rfl, rfl, fun g hg ↦ ?_, rfl, fun q hq ↦ ?_,
    fun q hq ↦ put_kept _ _ _ q (put_kept _ _ _ q hq), ?_, ?_⟩, fun Rd Wr post hS hW h ↦ ?_⟩
  · show r - 24#64 - 8#64 = _
    bv_omega
  · cases g <;> first | rfl | (exact absurd hg (by decide))
  · exact (put_out fun h ↦ hq (.inr (h32 q h))).trans (put_out fun h ↦ hq (.inl h))
  · exact (put_word m2.dmem a (reg m2 .rax)).of_agree fun i hi ↦ put_out fun h ↦ hdis _ (h32' _ h) (inRange_ofNat hi (by decide))
  · exact (retOf_word (put_word d1 (r - 24#64 - 8#64) (Host.addrOf (k + 11 + 1)).toBitVec)).trans (Int64.ofBitVec_toBitVec _)
  refine .step _ _ (load_step (hc 6 (by decide)) (a := r - 24#64) (v := a) (disp_addr hsp (by rw [s_0, BitVec.add_zero])) hw ?_
    (fun q hq ↦ (hS q (h24 q hq)).1) rfl) ?_
  · unfold NoWrap; bv_omega
  rintro _ rfl
  refine .step _ _ (store_step (hc 7 (by decide)) (a := a) (disp_addr (v := a) rfl (by rw [s_0, BitVec.add_zero])) hma hwa hW rfl) ?_
  rintro _ rfl
  refine .step _ _ (load_step (hc 8 (by decide)) (a := r - 16#64) (v := p) (disp_addr (v := r - 24#64) hsp (by rw [s_8]; bv_omega))
    (hp.of_agree fun i hi ↦ put_out fun h ↦ hdis _ (h16 _ (inRange_ofNat hi (by decide))) h) ?_ (fun q hq ↦ (hS q (h16 q hq)).1) rfl) ?_
  · unfold NoWrap; bv_omega
  rintro _ rfl
  refine .step _ _ (lea_step (hc 9 (by decide)) (v := p + 16#64) (disp_addr (v := p) rfl (by rw [s_16])) rfl) ?_
  rintro _ rfl
  refine .step _ _ (lea_step (hc 10 (by decide)) (v := p + 32#64) (disp_addr (v := p) rfl (by rw [s_32])) rfl) ?_
  rintro _ rfl
  refine .step _ _ (call_at (hc 11 (by decide)) (b := r - 24#64 - 8#64) (congrArg (· - 8#64) hsp) (fun i hi ↦ put_kept _ _ _ _ ?_) ?_
    (fun q hq ↦ (hS q (h32' q hq)).2) h) fun _ h ↦ .done _ h
  · rw [show r - 24#64 - 8#64 = r - 32#64 by bv_omega]
    exact hms i hi
  · unfold NoWrap; bv_omega

/-- `malloc`'s entry in the closure's code, from the closure's entry `m0`. -/
structure AtInit (k : Nat) (m0 m1 : MachineData) : Prop where
  rsp : rspOf m1 = rspOf m0 - 16#64
  rdi : reg m1 .rdi = 64#64
  saved : ∀ g, calleeSaved g = true → m1.regs.get64 g = m0.regs.get64 g
  df : m1.df = m0.df
  same : SameOutside m0.dmem m1.dmem (InRange (rspOf m0 - 16#64) 16)
  kept : Kept m0.dmem m1.dmem
  addr : WordAt m1.dmem (rspOf m0 - 8#64) 8 (reg m0 .rdi + 24#64).toNat
  ret : retOf m1 = Host.addrOf (k + 5)

/-- **From the closure's entry to `malloc`'s.** -/
theorem run_init (hc : InitAt k) (m0 : MachineData) (hsp : 16 ≤ (rspOf m0).toNat)
    (hm : ∀ q, InRange (rspOf m0 - 16#64) 16 q → (m0.dmem.get? q).isSome) :
    ∃ m1, AtInit k m0 m1 ∧ ∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop),
      (∀ q, InRange (rspOf m0 - 16#64) 16 q → Wr q) → post ⟨m1, Kraken.label! "malloc"⟩ →
      Eventually (step1In Host.exe Rd Wr) post ⟨m0, Host.addrOf k⟩ := by
  have hlt := (rspOf m0).isLt
  let r : BitVec 64 := rspOf m0 - 8#64
  let a : BitVec 64 := m0.regs.get64 .rdi + 24#64
  have ha : ∀ q, InRange r 8 q → InRange (rspOf m0 - 16#64) 16 q := fun q hq ↦ by
    simp only [r] at hq; unfold InRange at *; bv_omega
  have hr : ∀ q, InRange (r - 8#64) 8 q → InRange (rspOf m0 - 16#64) 16 q := fun q hq ↦ by
    simp only [r] at hq; unfold InRange at *; bv_omega
  let r1 := (m0.regs.set64 .rax a).set64 .rsp r
  let d1 := put m0.dmem r a
  let r2 := r1.set64 .rdi 64#64
  refine ⟨{ m0 with regs := r2.set64 .rsp (r - 8#64), dmem := put d1 (r - 8#64) (Host.addrOf (k + 4 + 1)).toBitVec }, ⟨?_, rfl, fun g hg ↦ ?_,
    rfl, fun q hq ↦ ?_, fun q hq ↦ put_kept _ _ _ q (put_kept _ _ _ q hq), ?_, ?_⟩, fun Rd Wr post hW h ↦ ?_⟩
  · show rspOf m0 - 8#64 - 8#64 = _
    bv_omega
  · cases g <;> first | rfl | (exact absurd hg (by decide))
  · exact (put_out fun h ↦ hq (hr q h)).trans (put_out fun h ↦ hq (ha q h))
  · refine (put_word m0.dmem r a).of_agree fun i hi ↦ put_out fun h ↦ ?_
    unfold InRange at h; bv_omega
  · exact (retOf_word (put_word d1 (r - 8#64) (Host.addrOf (k + 4 + 1)).toBitVec)).trans (Int64.ofBitVec_toBitVec _)
  refine .step _ _ (lea_step (hc 0 (by decide)) (v := a) (disp_addr (v := m0.regs.get64 .rdi) rfl (by rw [s_24])) rfl) ?_
  rintro _ rfl
  refine .step _ _ (lea_step (hc 1 (by decide)) (v := r) (disp_addr (v := rspOf m0) rfl (by rw [s_neg8]; exact (BitVec.sub_eq_add_neg _ _).symm)) rfl) ?_
  rintro _ rfl
  refine .step _ _ (store_step (hc 2 (by decide)) (a := r) (disp_addr (v := r) rfl (by rw [s_0, BitVec.add_zero]))
    (fun i hi ↦ hm _ (ha _ (inRange_ofNat hi (by decide)))) ?_ (fun q hq ↦ hW q (ha q hq)) rfl) ?_
  · unfold NoWrap; simp only [r]; bv_omega
  rintro _ rfl
  refine .step _ _ (movi_step (hc 3 (by decide)) rfl) ?_
  rintro _ rfl
  refine .step _ _ (call_step (hc 4 (by decide)) (fun i hi ↦ put_kept _ _ _ _ (hm _ (hr _ (inRange_ofNat hi (by decide))))) ?_
    (fun q hq ↦ hW q (hr q hq)) h) fun _ h ↦ .done _ h
  show (r - 8#64).toNat + 8 ≤ 2 ^ 64
  simp only [r]; bv_omega

/-- A return to `ra`, with RSP `r` before it, from `m2`. -/
structure AtRet (r : BitVec 64) (m2 m3 : MachineData) : Prop where
  rsp : rspOf m3 = r + 8#64
  saved : ∀ g, calleeSaved g = true → m3.regs.get64 g = m2.regs.get64 g
  df : m3.df = m2.df

/-- **From `malloc`'s return to the closure's**: the pointer goes to the word at `a`. -/
theorem run_value (hc : InitAt k) {m2 : MachineData} {r a : BitVec 64} {ra : Int64} (hr : 8 ≤ r.toNat) (hr' : r.toNat + 8 ≤ 2 ^ 64)
    (hsp : rspOf m2 = r - 8#64) (hw : WordAt m2.dmem (r - 8#64) 8 a.toNat) (hra : retOf { m2 with regs := m2.regs.set64 .rsp r } = ra)
    (hma : Mapped m2.dmem a 8) (hwa : NoWrap a 8) (hmr : Mapped m2.dmem r 8) (hdis : ∀ q, InRange r 8 q → ¬ InRange a 8 q) :
    ∃ m3, AtRet r m2 m3 ∧ m3.dmem = put m2.dmem a (reg m2 .rax) ∧ ∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop),
      (∀ q, InRange (r - 8#64) 16 q → Rd q) → (∀ q, InRange a 8 q → Wr q) → post ⟨m3, ra⟩ →
      Eventually (step1In Host.exe Rd Wr) post ⟨m2, Host.addrOf (k + 5)⟩ := by
  let r1 := m2.regs.set64 .rcx a
  let d1 := put m2.dmem a (reg m2 .rax)
  refine ⟨{ m2 with regs := (r1.set64 .rsp r).set64 .rsp (r + 8), dmem := d1 }, ⟨rfl, fun g hg ↦ ?_, rfl⟩, rfl, fun Rd Wr post hRd hWr h ↦ ?_⟩
  · cases g <;> first | rfl | (exact absurd hg (by decide))
  refine .step _ _ (load_step (hc 5 (by decide)) (a := r - 8#64) (v := a) (disp_addr hsp (by rw [s_0, BitVec.add_zero])) hw ?_
    (fun q hq ↦ hRd q (by unfold InRange at *; bv_omega)) rfl) ?_
  · unfold NoWrap; bv_omega
  rintro _ rfl
  refine .step _ _ (store_step (hc 6 (by decide)) (a := a) (disp_addr (v := a) rfl (by rw [s_0, BitVec.add_zero])) hma hwa hWr rfl) ?_
  rintro _ rfl
  refine .step _ _ (lea_step (hc 7 (by decide)) (v := r) (disp_addr (v := r - 8#64) hsp (by rw [s_8]; bv_omega)) rfl) ?_
  rintro _ rfl
  refine .step _ _ (retq_step (hc 8 (by decide)) (fun i hi ↦ put_kept _ _ _ _ (hmr i hi)) hr'
    (fun q hq ↦ hRd q ?_) (post := post) ?_) fun _ h ↦ .done _ h
  · have hq : InRange r 8 q := hq
    unfold InRange at *; bv_omega
  · have e : retOf { m2 with regs := r1.set64 .rsp r, dmem := d1 } = ra := by
      rw [← hra]
      exact retOf_congr (m := { m2 with regs := m2.regs.set64 .rsp r }) rfl fun q hq ↦ put_out (hdis q hq)
    exact e ▸ h

/-- **From `Once::call`'s return to the claim's.** -/
theorem run_ret (hc : PairAt k) {m2 : MachineData} {r : BitVec 64} {ra : Int64} (hr' : r.toNat + 8 ≤ 2 ^ 64)
    (hsp : rspOf m2 = r - 24#64) (hra : retOf { m2 with regs := m2.regs.set64 .rsp r } = ra) (hmr : Mapped m2.dmem r 8) :
    ∃ m3, AtRet r m2 m3 ∧ m3.dmem = m2.dmem ∧ ∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop),
      (∀ q, InRange r 8 q → Rd q) → post ⟨m3, ra⟩ → Eventually (step1In Host.exe Rd Wr) post ⟨m2, Host.addrOf (k + 12)⟩ := by
  refine ⟨{ m2 with regs := (m2.regs.set64 .rsp r).set64 .rsp (r + 8) }, ⟨rfl, fun g hg ↦ ?_, rfl⟩, rfl, fun Rd Wr post hRd h ↦ ?_⟩
  · cases g <;> first | rfl | (exact absurd hg (by decide))
  refine .step _ _ (lea_step (hc 12 (by decide)) (v := r) (disp_addr (v := r - 24#64) hsp (by rw [s_24]; bv_omega)) rfl) ?_
  rintro _ rfl
  exact .step _ _ (retq_step (hc 13 (by decide)) hmr hr' hRd (post := post) (hra ▸ h)) fun _ h ↦ .done _ h

end

end ProverAsm.Runtime.LibcWitness

end
