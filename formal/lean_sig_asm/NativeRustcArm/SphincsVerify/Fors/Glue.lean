module

public import NativeRustcArm.SphincsVerify.Step
public import NativeRustcArm.SphincsVerify.Glue
public import NativeRustcArm.SphincsVerify.Rev
public import NativeRustcArm.SphincsVerify.Fors.Arith
public import NativeRustcArm.SphincsVerify.Epilogue
public import NativeRustcArm.Hasher.Bytes

/-!
# The FORS trees' glue

The frame's symbolic states with bounds and literal words (`fS`), what they need to describe a
state of the frame (`Run.fs_match`), the wrappers of `Step` over them (`Run.frameCallG`,
`Run.frameFallG`, `Run.frameBrG`), and a write's bytes (`write_reg`, `write_zeros`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- The frame's symbolic state: the registers `k`, the bounds `bs`, the literal words `ws`. -/
def fS (k : List (XReg × Sym)) (bs : List (Sym × Nat) := []) (ws : List Write := []) : SState :=
  { init [(14592, true)] (.ptr 0 0) ((.X29, .ptr 0 14496) :: k) [] bs with mem := ws }

/-- A literal 64-bit word in the frame. -/
def litW (off v : Nat) : Write := ⟨0, off, 8, .lit v⟩

theorem fS_nil (k : List (XReg × Sym)) : fS k [] [] = frameS k := rfl

/-- The literal words `ws` are in the frame's memory. -/
def Run.LitOK (r : Run) (m : MachineData) (ws : List Write) : Prop :=
  ∀ w ∈ ws, ∃ o v, w = litW o v ∧ BytesAt m.dmem (r.off o) (wordBytes v.toUInt64)

theorem Run.litOK_nil (r : Run) (m : MachineData) : r.LitOK m [] := fun _ h ↦ by cases h

theorem Run.litOK_cons (r : Run) {m : MachineData} {o v : Nat} {ws : List Write}
    (h : BytesAt m.dmem (r.off o) (wordBytes v.toUInt64)) (hw : r.LitOK m ws) :
    r.LitOK m (litW o v :: ws) := by
  intro w hw'
  rcases List.mem_cons.mp hw' with rfl | hw'
  · exact ⟨o, v, rfl, h⟩
  · exact hw w hw'

section
variable [Labels]

/-- The bounds `bs` hold of the frame's registers. -/
def Run.BoundOK (r : Run) (m : MachineData) (bs : List (Sym × Nat)) : Prop :=
  AllOf (fun p ↦ (p.1.eval (r.env m)).toNat < p.2) bs

/-- A literal word's bytes in the frame: its bytes are the literal's `byteOf`s. -/
theorem lit_bytes' {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {o v : Nat}
    (h : BytesAt m.dmem (r.off o) (wordBytes v.toUInt64)) :
    ∀ i < 8, m.dmem.get? (r.base + BitVec.ofNat 64 (o + i)) =
      some (byteOf ((Sym.lit v).eval (r.env m vars)) i) := by
  intro i hi
  have hb := h i (by rw [length_wordBytes]; exact hi)
  have this := bytes_word (BitVec.ofNat 64 v)
  have hw : UInt64.ofBitVec (BitVec.ofNat 64 v) = v.toUInt64 := rfl
  rw [hw] at this
  have e : (wordBytes v.toUInt64)[i]'(by rw [length_wordBytes]; exact hi) =
      byteOf (BitVec.ofNat 64 v) i := by
    rw [List.getElem_of_eq this.symm]
    simp
  rw [show r.base + BitVec.ofNat 64 (o + i) = r.off o + BitVec.ofNat 64 i by rw [Run.off_add]; rfl,
    hb, e]
  rfl

theorem memByte_lits {r : Run} {m : MachineData} (ws : List Write) (hws : r.LitOK m ws) (i : Nat) :
    memByte (r.env m) ws 0 r.base i = m.dmem.get? (r.base + BitVec.ofNat 64 i) := by
  induction ws with
  | nil => simp [memByte, findWrite]
  | cons w ws ih =>
    have ih' := ih fun w' h ↦ hws w' (List.mem_cons_of_mem _ h)
    by_cases hc : w.r = 0 ∧ w.off ≤ i ∧ i < w.off + w.n
    · obtain ⟨o, v, rfl, hbytes⟩ := hws _ List.mem_cons_self
      have hc2 : 0 = 0 ∧ o ≤ i ∧ i < o + 8 := hc
      obtain ⟨-, h1, h2⟩ := hc2
      have := lit_bytes' (r := r) (m := m) (vars := fun _ ↦ 0) (o := o) (v := v) hbytes (i - o)
        (by omega)
      rw [show o + (i - o) = i by omega] at this
      simp only [memByte, findWrite_cons, litW, h1, h2, and_self, ↓reduceIte]
      exact this.symm
    · simp only [memByte, findWrite_cons, hc, ↓reduceIte] at ih' ⊢
      exact ih'

/-- **A state with literal words the memory holds**. -/
theorem Run.match_lits {r : Run} {m : MachineData} {S : SState}
    (hm : Match (r.env m) S m) (hS : S.mem = []) {ws : List Write} (hws : r.LitOK m ws) :
    Match (r.env m) { S with mem := ws } m where
  regs := hm.regs
  sp := hm.sp
  flags := hm.flags
  regions := hm.regions
  labels := hm.labels
  bounds := hm.bounds
  aliases := hm.aliases
  outside := hm.outside
  mem r' b' n' hb' i hi := by
    have hb0 : (r.env m).regions[r']? = some (b', n') := hb'
    have hr : r' = 0 ∧ b' = r.base ∧ n' = 14592 := by
      cases r' with
      | zero => simp [Run.env, Env.ofMachine] at hb0; exact ⟨rfl, hb0.1.symm, hb0.2.symm⟩
      | succ k => simp [Run.env, Env.ofMachine] at hb0
    obtain ⟨rfl, rfl, rfl⟩ := hr
    rw [hm.mem 0 _ _ hb' i hi, hS]
    show memByte (r.env m) [] 0 r.base i = memByte (r.env m) ws 0 r.base i
    rw [memByte_lits [] (r.litOK_nil m), memByte_lits ws hws]

/-- **The frame's symbolic state** `fS k bs ws` describes a state of the frame. -/
theorem Run.fs_match (r : Run) (hpre : r.Pre) {m : MachineData} (hK : Keep r m)
    {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write} (hk : KnownOK r m k)
    (hb : r.BoundOK m bs) (hws : r.LitOK m ws) : Match (r.env m) (fS k bs ws) m := by
  have h0 := r.match_frame hpre hK.1 (known := (.X29, .ptr 0 14496) :: k) (labels := [])
    (bounds := bs) (aliases := [])
    (known_cons (o := 14496) hK.1.2.1 hk) trivial hb trivial
  exact Run.match_lits h0 rfl hws


/-! ## Bytes of the frame -/

omit [Labels] in
theorem bytesAt_slice' {r : Run} {d : DataMem} {o : Nat} {bs : List UInt8}
    (h : BytesAt d (r.off o) bs) (a n : Nat) :
    BytesAt d (r.off (o + a)) ((bs.drop a).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [Run.off_add, show o + a + i = o + (a + i) by omega, ← Run.off_add, h (a + i) (by omega)]
  simp

omit [Labels] in
theorem bytesAt_prefix {r : Run} {d : DataMem} {o : Nat} {p q : List UInt8}
    (h : BytesAt d (r.off o) (p ++ q)) : BytesAt d (r.off o) p := fun i hi ↦ by
  rw [h i (by simp; omega), List.getElem_append_left hi]

/-- **A register written**: its low bytes. -/
theorem write_reg {r : Run} {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {o n : Nat} (hle : o + n ≤ 14592) {x : XReg}
    (hw : ∀ i < n, findWrite 0 (o + i) S.mem = some (.reg x, i)) {bs : List UInt8}
    (hbs : (List.range n).map (byteOf (m.regs.getXReg x).toBitVec) = bs) :
    BytesAt m'.dmem (r.off o) bs :=
  r.write_bytes hm hle hw hbs

/-- The `n` bytes at `o` of region 0 are each the newest write of a literal zero (decided on a
literal state). -/
def zeroW (ws : List Write) (o n : Nat) : Bool :=
  (List.range n).all fun i ↦ match findWrite 0 (o + i) ws with
    | some (.lit 0, _) => true
    | _ => false

/-- **Zeros written.** -/
theorem write_zeros {r : Run} {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {o n : Nat} (hle : o + n ≤ 14592)
    (hz : zeroW S.mem o n = true) : BytesAt m'.dmem (r.off o) (List.replicate n 0) := by
  intro i hi
  rw [List.length_replicate] at hi
  have h := List.all_eq_true.mp hz i (List.mem_range.mpr hi)
  rw [Run.off_add, show r.off (o + i) = r.base + BitVec.ofNat 64 (o + i) from rfl,
    hm.mem 0 r.base 14592 rfl (o + i) (by omega), List.getElem_replicate]
  unfold memByte
  split at h
  · rename_i t hf
    rw [hf]
    simp only [Sym.eval, Option.some.injEq]
    rw [byteOf_mod]
    simp
  · cases h

omit [Labels] in
theorem binadd64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp [BinOp.apply]

/-- A register's value, as the register of the frame's environment. -/
theorem eval_reg {r : Run} {m : MachineData} {vars : Nat → BitVec 64} (x : XReg) :
    (Sym.reg x).eval (r.env m vars) = (m.regs.getXReg x).toBitVec := rfl

end

/-- A load of the key pair's 4 bytes is the word the trees' loop built. -/
theorem Run.load_kp (r : Run) {m : MachineData} {vars : Nat → BitVec 64} {x : UInt64}
    (hx : x.toNat < 256) (h : BytesAt m.dmem (r.off 232) (be32 x.toUInt32)) :
    (r.env m vars).load 0 232 4 = (x <<< 24).toBitVec := by
  rw [Env.load_of_bytesAt (n := 4) (bs := be32 x.toUInt32) rfl
    (by show BytesAt m.dmem (r.base + BitVec.ofNat 64 232) _; exact h)]
  have hk : be32 x.toUInt32 = (List.range 4).map (byteOf (x <<< 24).toBitVec) := by
    have := (bytes_kp x hx).symm
    exact this
  have hb := Sym.ofBytes_byteOf (x <<< 24).toBitVec 0 4
  simp only [Nat.zero_add] at hb
  rw [hk, hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have h8 : x.toNat * 2 ^ 24 < 2 ^ 32 := by omega
  have e : (x <<< 24).toBitVec.toNat = x.toNat * 2 ^ 24 := by
    rw [UInt64.toBitVec_shiftLeft, show UInt64.toBitVec 24 % 64 = 24#64 by decide,
      BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat]
    show x.toNat * 2 ^ (24 % 2 ^ 64) % 2 ^ 64 = _
    rw [show 24 % 2 ^ 64 = 24 from rfl]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le h8 (Nat.pow_le_pow_right (by omega) (by omega)))
  simp only [BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one, e]
  omega

/-! ## Blocks and calls from `fS` -/

section
variable [NativeRustcArm.Host]

/-- **A block of the frame, then its callee.** -/
theorem Run.frameCallG (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write}
    {S' : SState} {l : Label} (hx : exec ds (fS k bs ws) = some (S', .call l))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ → P m₁ ∧
      ∀ m₂, Q m₁ m₂ → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  exact Run.callStep r hp hb hj hwf hx (r.fs_match hpre hK hk hbs hws) hspec fun m₁ hm₁ ↦
    h m₁ hm₁ (hK.of_block hpre hm₁ hwf hok) fun _ _ ho hn hb ↦ r.bytesAt_kept hpre hm₁ hwf ho hb hn

/-- **A block of the frame falling through.** -/
theorem Run.frameFallG (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') (hne : ds ≠ []) {k : List (XReg × Sym)} {bs : List (Sym × Nat)}
    {ws : List Write} {S' : SState} (hx : exec ds (fS k bs ws) = some (S', .fall))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  exact Run.fallStep r hp hb hj hne hwf hx (r.fs_match hpre hK hk hbs hws) fun m₁ hm₁ ↦
    h m₁ hm₁ (hK.of_block hpre hm₁ hwf hok) fun _ _ ho hn hb ↦ r.bytesAt_kept hpre hm₁ hwf ho hb hn

theorem pcOk_jump {env : Env} {l : Label} {next : Int64} {st : MachineState} {pc : Int64}
    (hl : Labels.label l = pc) (h : PcOk env (.jump l) next st) : st.pc = pc :=
  h.trans hl

theorem pcOk_true {env : Env} {l : Label} {next : Int64} {st : MachineState} {pc : Int64}
    (hl : Labels.label l = pc) (h : PcOk env (.cond (.lit true) l) next st) : st.pc = pc := by
  simpa [PcOk, SBool.eval, hl] using h

theorem pcOk_false {env : Env} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond (.lit false) l) next st) : st.pc = next := by
  simpa [PcOk, SBool.eval] using h

/-- **A block of the frame ending in a branch** to `j'`. -/
theorem Run.frameBrG (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hne : ds ≠ []) {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write}
    {S' : SState} {x : Exit} (hx : exec ds (fS k bs ws) = some (S', x))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws) {R : MachineState → Prop}
    (hpc : ∀ (env : Env) (st : MachineState),
      PcOk env x (NativeRustcArm.Host.addrOf (r.k + j + ds.length)) st → st.pc = r.pc j')
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hk' := hb.trans hp.1 hne
  refine exec_then hk' hx hwf (r.fs_match hpre hK hk hbs hws) fun st hm' hpc' ↦ ?_
  have := hpc _ _ hpc'
  obtain ⟨m₁, pc⟩ := st
  simp only at this
  subst this
  exact h m₁ hm' (hK.of_block hpre hm' hwf hok) fun _ _ ho hn hb ↦
    r.bytesAt_kept hpre hm' hwf ho hb hn

end

end

end NativeRustcArm.SphincsVerifyProof
