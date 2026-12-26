module

public import ProverAsm.Runtime.OpenVal
public import ProverAsm.Runtime.QuietKit

/-!
# A dispatch site's window: what the check's states mean, and its plain instructions

`Ctx` is a site's data: the pool, the workers' array, the frame, the registers and own slots at the opening. A state of the check describes a machine state for an index `t` and a value `w`
of the `Once` word read last (`Sat`): the registers and ZF (`RegS`), and the memory (`MemS`). `plain_ok`: an instruction that the check accepts uses the one word that it names, and ends in
one of the check's next states.
-/

namespace ProverAsm.Runtime.Open

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Quiet (Frag allAcc_imp instr_ok)

@[expose] public section

/-- The kinds of memory that the window uses. -/
inductive Zone | pool | arr | recd | own | stk | got
  deriving DecidableEq

/-- A site at the opening: `F` RSP in its frame, `N` the stack below `drain`'s call, `ini` the registers, `sl` the own slots, `g0` the generation, `thr` the workers' records. -/
structure Ctx where
  p : BitVec 64
  wp : BitVec 64
  F : BitVec 64
  T : Nat
  N : Nat
  ini : Reg64 → BitVec 64
  sl : Nat → BitVec 64
  g0 : BitVec 64
  thr : Nat → BitVec 64
  C : Cert
  m : MachineData

/-- The own slots. -/
def Cert.own (C : Cert) : List Nat := C.rd ++ C.wr

namespace Ctx
variable (K : Ctx)

/-- The variables. -/
def v (t : Nat) (w : BitVec 64) (i : Nat) : BitVec 64 :=
  match i with
  | 0 => K.F
  | 1 => K.p
  | 2 => BitVec.ofNat 64 K.T
  | 3 => K.wp
  | 4 => BitVec.ofNat 64 t
  | 5 => K.thr (t + 1)
  | 6 => K.g0
  | 7 => w
  | i => if i < 100 then K.ini ((allRegs[i - 20]?).getD .rax) else K.sl (i - 100)

/-- The environment of the values. -/
def E (t : Nat) (w : BitVec 64) : Env := Env.ofMachine K.m [] (K.v t w)

def In [Kraken.Labels] : Zone → BitVec 64 → Prop
  | .pool, q => InRange K.p poolBytes q
  | .arr, q => InRange K.wp (24 * K.T) q
  | .recd, q => ∃ i, 0 < i ∧ i < K.T ∧ InRange (K.thr i) threadBytes q
  | .own, q => ∃ o ∈ K.C.own, InRange (K.F + BitVec.ofNat 64 o) 8 q
  | .stk, q => InRange (K.F - 8#64 - BitVec.ofNat 64 K.N) (K.N + 8) q
  | .got, q => InRange (gotAddr "syscall") 8 q

/-- What a site must know of its addresses: nothing wraps around, and the kinds of memory are apart. -/
structure Ok [Kraken.Labels] : Prop where
  two : 2 ≤ K.T
  arr : K.wp.toNat + 24 * K.T ≤ 2 ^ 64
  pool : K.p.toNat + poolBytes ≤ 2 ^ 64
  recd : ∀ i, 0 < i → i < K.T → (K.thr i).toNat + threadBytes ≤ 2 ^ 64
  got : (gotAddr "syscall").toNat + 8 ≤ 2 ^ 64
  stk : K.N + 8 ≤ K.F.toNat
  own : ∀ o ∈ K.C.own, K.F.toNat + o + 8 ≤ 2 ^ 64
  sep : ∀ o ∈ K.C.own, ∀ o' ∈ K.C.own, o ≠ o' → o + 8 ≤ o' ∨ o' + 8 ≤ o
  excl : ∀ z z' q, K.In z q → K.In z' q → z = z'

end Ctx

/-- The `n` bytes from `a` are `v`'s. -/
def Bytes (d : DataMem) (a : BitVec 64) (n : Nat) (v : BitVec 64) : Prop := ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i)

/-- The memory that no instruction of the window changes, and what is mapped. -/
structure Mem [Kraken.Labels] (K : Ctx) (d : DataMem) : Prop where
  wp : Bytes d (K.p + BitVec.ofNat 64 576) 8 K.wp
  len : Bytes d (K.p + BitVec.ofNat 64 584) 8 (BitVec.ofNat 64 K.T)
  got : Bytes d (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec
  map : ∀ z q, K.In z q → (d.get? q).isSome
  hdl : ∀ i, 0 < i → i < K.T → WordAt d (onceAddr K.wp i) 4 0 → Bytes d (K.wp + BitVec.ofNat 64 (24 * i)) 8 (K.thr i)

/-- The registers and ZF. -/
structure RegS [Kraken.Labels] (K : Ctx) (t : Nat) (w : BitVec 64) (s : St) (d : MachineData) : Prop where
  regs : ∀ x ∈ s.regs, pureS [] x.2 = true ∧ d.regs.get64 x.1 = x.2.eval (K.E t w)
  zf : ∀ c, s.zf = some c → pureB [] c = true ∧ d.status.zf = c.eval (K.E t w)

/-- The memory. -/
structure MemS [Kraken.Labels] (K : Ctx) (t : Nat) (w : BitVec 64) (s : St) (d : DataMem) : Prop where
  slots : ∀ x ∈ s.slots, pureS [4, 5, 7] x.2 = true ∧ x.1 ∈ K.C.own ∧ Bytes d (K.F + BitVec.ofNat 64 x.1) 8 (x.2.eval (K.E t w))
  gen : pureS [4, 5, 7] s.gen = true ∧ Bytes d K.p 8 (s.gen.eval (K.E t w))
  mem : Mem K d
  started : s.started = true → s.ph = .loop → WordAt d (onceAddr K.wp (t + 1)) 4 0
  cut : s.ph = .loop ∨ s.ph = .round → t + 1 < K.T
  w32 : w.toNat < 2 ^ 32
  w0 : s.ph = .loop → w = 0#64 → WordAt d (onceAddr K.wp (t + 1)) 4 0

/-- **The machine state is one that the check's state describes**, for the index `t` and the `Once` word `w`. -/
structure Sat [Kraken.Labels] (K : Ctx) (t : Nat) (w : BitVec 64) (s : St) (d : MachineData) : Prop where
  regs : RegS K t w s d
  mem : MemS K t w s d.dmem
  df : d.df = false

end

public section

/-! ## Bytes -/

theorem inRange_iff {a q : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) : InRange a n q ↔ a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := q.isLt
  omega

theorem inRange_at {a : BitVec 64} {i n : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) :=
  Quiet.inRange_add a hi hn

theorem at_off (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem Bytes.congr {d d' : DataMem} {a : BitVec 64} {n : Nat} {v : BitVec 64} (h : Bytes d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : Bytes d' a n v :=
  fun i hi ↦ (he i hi).trans (h i hi)

theorem byteOf_eq (x : BitVec 64) (i : Nat) : byteOf x i = UInt8.ofNat (x.toNat / 256 ^ i) := by
  unfold byteOf
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

theorem Bytes.of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hv : v < 2 ^ 64) : Bytes d a n (BitVec.ofNat 64 v) := fun i hi ↦ by
  rw [h.byte hi, byteOf_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem Bytes.wordAt {d : DataMem} {a : BitVec 64} {n : Nat} {v : BitVec 64} (h : Bytes d a n v) (hv : v.toNat < 256 ^ n) : WordAt d a n v.toNat :=
  wordAt_of_digits hv fun i hi ↦ by rw [h i hi, byteOf_eq]

/-! ## Values of the variables -/

theorem Ctx.v_eq (K : Ctx) {t t' : Nat} {w w' : BitVec 64} {i : Nat} (h4 : i = 4 ∨ i = 5 → t = t') (h7 : i = 7 → w = w') : K.v t w i = K.v t' w' i := by
  unfold Ctx.v
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [h4 (.inl rfl)]
  · rw [h4 (.inr rfl)]
  · rfl
  · exact h7 rfl
  · rfl

variable [Kraken.Labels] {K : Ctx} {t : Nat} {w : BitVec 64} {s : St}

/-- A value without the loop's variables is the same for each index. -/
theorem eval_fix {t' : Nat} {w' : BitVec 64} {x : Sym} (h : pureS [4, 5, 7] x = true) : x.eval (K.E t w) = x.eval (K.E t' w') :=
  pureS_eval (vs := [4, 5, 7]) (fun i hi ↦ K.v_eq (fun h' ↦ by rcases h' with rfl | rfl <;> cases hi) fun h' ↦ by subst h'; cases hi) x h

/-- A value without the `Once` word. -/
theorem eval_fix7 {w' : BitVec 64} {x : Sym} (h : pureS [7] x = true) : x.eval (K.E t w) = x.eval (K.E t w') :=
  pureS_eval (vs := [7]) (fun i hi ↦ K.v_eq (fun _ ↦ rfl) fun h' ↦ by subst h'; cases hi) x h

theorem evalB_fix7 {w' : BitVec 64} {c : SBool} (h : pureB [7] c = true) : c.eval (K.E t w) = c.eval (K.E t w') :=
  pureB_eval (vs := [7]) (fun i hi ↦ K.v_eq (fun _ ↦ rfl) fun h' ↦ by subst h'; cases hi) c h

/-- A value with only variables is the same in each environment with these variables. -/
theorem eval_env {E : Env} (hE : E.vars = K.v t w) {x : Sym} (h : pureS [] x = true) : x.eval E = x.eval (K.E t w) :=
  pureS_eval (vs := []) (fun i _ ↦ by rw [hE]; rfl) x h

theorem evalB_env {E : Env} (hE : E.vars = K.v t w) {c : SBool} (h : pureB [] c = true) : c.eval E = c.eval (K.E t w) :=
  pureB_eval (vs := []) (fun i _ ↦ by rw [hE]; rfl) c h

omit [Kraken.Labels] in
theorem pureS_nil {vs : List Nat} {x : Sym} (h : pureS vs x = true) : pureS [] x = true :=
  pureS_mono (fun i hi ↦ by cases hi) x h

/-! ## Memory -/

/-- A change off the words that the window reads. -/
theorem Mem.frame {d d' : DataMem} (h : Mem K d) (hk : ∀ q, (d.get? q).isSome → (d'.get? q).isSome)
    (hp : ∀ q, InRange (K.p + BitVec.ofNat 64 576) 16 q → d'.get? q = d.get? q)
    (ha : ∀ q, K.In .arr q → d'.get? q = d.get? q) (hg : ∀ q, K.In .got q → d'.get? q = d.get? q) (hT : 24 * K.T ≤ 2 ^ 64) : Mem K d' where
  wp := h.wp.congr fun i hi ↦ hp _ (inRange_at (by omega) (by decide))
  len := h.len.congr fun i hi ↦ hp _ (by
    rw [show K.p + BitVec.ofNat 64 584 + BitVec.ofNat 64 i = K.p + BitVec.ofNat 64 576 + BitVec.ofNat 64 (8 + i) by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]]
    exact inRange_at (by omega) (by decide))
  got := h.got.congr fun i hi ↦ hg _ (inRange_at hi (by decide))
  map z q hq := hk q (h.map z q hq)
  hdl i h0 hi ho := by
    have harr : ∀ o < 24, d'.get? (K.wp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) = d.get? (K.wp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) :=
      fun o ho ↦ ha _ (by
        show InRange K.wp (24 * K.T) _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_at (by omega) hT)
    refine (h.hdl i h0 hi (ho.of_agree fun j hj ↦ ?_)).congr fun j hj ↦ harr j (by omega)
    have := harr (8 + j) (by omega)
    unfold onceAddr workerBytes workerOnce
    rw [BitVec.ofNat_add 8 j, ← BitVec.add_assoc, BitVec.add_assoc K.wp, ← BitVec.ofNat_add] at this
    exact this.symm

theorem MemS.once_congr {d d' : DataMem} {i : Nat} (hi : i < K.T) (hT : 24 * K.T ≤ 2 ^ 64) (ha : ∀ q, K.In .arr q → d'.get? q = d.get? q)
    (h : WordAt d (onceAddr K.wp i) 4 0) : WordAt d' (onceAddr K.wp i) 4 0 :=
  h.of_agree fun j hj ↦ ha _ (by
    show InRange K.wp (24 * K.T) _
    unfold onceAddr workerBytes workerOnce
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_at (by omega) hT)

/-- **A change off all that the state speaks of.** -/
theorem MemS.frame (hK : K.Ok) {d d' : DataMem} (h : MemS K t w s d) (hk : ∀ q, (d.get? q).isSome → (d'.get? q).isSome)
    (hs : ∀ z q, z ≠ .recd → z ≠ .stk → K.In z q → d'.get? q = d.get? q) : MemS K t w s d' := by
  have hT : 24 * K.T ≤ 2 ^ 64 := by have := hK.arr; omega
  have hpool : ∀ {q o n}, o + n ≤ poolBytes → InRange (K.p + BitVec.ofNat 64 o) n q → d'.get? q = d.get? q := fun ho hq ↦ hs .pool _ nofun nofun (by
    show InRange K.p poolBytes _
    unfold InRange poolBytes at *
    bv_omega)
  have harr := fun q ↦ hs .arr q nofun nofun
  exact {
    slots := fun x hx ↦ by
      obtain ⟨h1, h2, h3⟩ := h.slots x hx
      exact ⟨h1, h2, h3.congr fun i hi ↦ hs .own _ nofun nofun ⟨x.1, h2, inRange_at hi (by decide)⟩⟩
    gen := ⟨h.gen.1, h.gen.2.congr fun i hi ↦ hs .pool _ nofun nofun (inRange_at (Nat.lt_of_lt_of_le hi (by decide)) (by decide))⟩
    mem := h.mem.frame hk (fun q hq ↦ hpool (by decide) hq) harr (fun q ↦ hs .got q nofun nofun) hT
    started := fun h1 h2 ↦ MemS.once_congr (h.cut (.inl h2)) hT harr (h.started h1 h2)
    cut := h.cut
    w32 := h.w32
    w0 := fun h1 h2 ↦ MemS.once_congr (h.cut (.inl h1)) hT harr (h.w0 h1 h2) }

/-! ## The words -/

/-- The word's address. -/
@[expose] def Ctx.adr (K : Ctx) (t : Nat) : Word → BitVec 64
  | .gen => K.p
  | .wp => K.p + BitVec.ofNat 64 576
  | .len => K.p + BitVec.ofNat 64 584
  | .hdl => K.wp + BitVec.ofNat 64 (24 * (t + 1))
  | .once => K.wp + BitVec.ofNat 64 (24 * (t + 1) + 8)
  | .flag => K.wp + BitVec.ofNat 64 (24 * (t + 1) + 16)
  | .park => K.thr (t + 1) + BitVec.ofNat 64 40
  | .got => gotAddr "syscall"
  | .slot o => K.F + BitVec.ofNat 64 o

@[expose] def Word.zone : Word → Zone
  | .gen | .wp | .len => .pool
  | .hdl | .once | .flag => .arr
  | .park => .recd
  | .got => .got
  | .slot _ => .own

theorem word_adr {E : Env} (hE : E.vars = K.v t w) {a : Sym} {x : Word} (h : word K.C a = some x) : a.eval E = K.adr t x := by
  have hv : ∀ i, E.vars i = K.v t w i := fun i ↦ by rw [hE]
  unfold word at h
  split at h
  · rename_i ha
    cases h
    subst ha
    simp only [Sym.eval]
    rfl
  have key : ∀ {y}, form a = y → a.eval E = den E y := fun hy ↦ by rw [← hy, form_eval]
  have lin : ∀ c : Nat, form a = (c, [(.var 3, 1), (.var 4, 24)]) → a.eval E = K.wp + BitVec.ofNat 64 (24 * t + c) := fun c hf ↦ by
    have h3 : E.vars 3 = K.wp := hv 3
    have h4 : E.vars 4 = BitVec.ofNat 64 t := hv 4
    rw [key hf]
    simp only [den, evalTerms, Sym.eval, h3, h4, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.one_mul]
    rw [BitVec.ofNat_add, BitVec.ofNat_mul]
    ac_rfl
  split at h
  · rename_i hf; cases h; rw [key hf]; simp [den, evalTerms, Sym.eval, hv, Ctx.v, Ctx.adr]
  · rename_i hf; cases h; rw [key hf]; simp [den, evalTerms, Sym.eval, hv, Ctx.v, Ctx.adr, BitVec.add_comm]
  · rename_i hf; cases h; rw [key hf]; simp [den, evalTerms, Sym.eval, hv, Ctx.v, Ctx.adr, BitVec.add_comm]
  · rename_i hf
    split at h
    · cases h; rw [key hf]; simp [den, evalTerms, Sym.eval, hv, Ctx.v, Ctx.adr, BitVec.add_comm]
    · cases h
  · rename_i hf; cases h; exact (lin 24 hf).trans (congrArg (fun n ↦ K.wp + BitVec.ofNat 64 n) (by omega : 24 * t + 24 = 24 * (t + 1)))
  · rename_i hf; cases h; exact (lin 32 hf).trans (congrArg (fun n ↦ K.wp + BitVec.ofNat 64 n) (by omega : 24 * t + 32 = 24 * (t + 1) + 8))
  · rename_i hf; cases h; exact (lin 40 hf).trans (congrArg (fun n ↦ K.wp + BitVec.ofNat 64 n) (by omega : 24 * t + 40 = 24 * (t + 1) + 16))
  · rename_i hf; cases h; rw [key hf]; simp [den, evalTerms, Sym.eval, hv, Ctx.v, Ctx.adr, BitVec.add_comm]
  · cases h

omit [Kraken.Labels] in
theorem word_own {a : Sym} {o : Nat} (h : word K.C a = some (.slot o)) : o ∈ K.C.own := by
  unfold word at h
  split at h
  · cases h
  split at h <;> try cases h
  split at h
  · rename_i ho
    cases h
    exact List.mem_append.2 ho
  · cases h

/-- **The word is data memory of its kind that does not wrap around.** -/
theorem word_ok (hK : K.Ok) {d : DataMem} (hs : MemS K t w s d) {x : Word} (hh : x.here s = true) (ho : ∀ o, x = .slot o → o ∈ K.C.own) :
    (K.adr t x).toNat + x.size ≤ 2 ^ 64 ∧ ∀ i < x.size, K.In x.zone (K.adr t x + BitVec.ofNat 64 i) := by
  have h1 := hK.arr
  have h2 := hK.pool
  have hT := hK.two
  have loop : s.ph = .loop → t + 1 < K.T := fun h ↦ hs.cut (.inl h)
  have pool : ∀ {o}, o + 8 ≤ poolBytes → (K.p + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, InRange K.p poolBytes (K.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o ho
    unfold poolBytes at *
    refine ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, fun i hi ↦ ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_at (by omega) (by decide)
  have arr : ∀ {o n}, o + n ≤ 24 → t + 1 < K.T → (K.wp + BitVec.ofNat 64 (24 * (t + 1) + o)).toNat + n ≤ 2 ^ 64 ∧
      ∀ i < n, InRange K.wp (24 * K.T) (K.wp + BitVec.ofNat 64 (24 * (t + 1) + o) + BitVec.ofNat 64 i) := by
    intro o n ho ht
    refine ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, fun i hi ↦ ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_at (by omega) (by omega)
  cases x with
  | gen =>
    have := pool (o := 0) (by decide)
    rw [show K.p + BitVec.ofNat 64 0 = K.p from BitVec.add_zero _] at this
    exact this
  | wp => exact pool (by decide)
  | len => exact pool (by decide)
  | hdl =>
    simp only [Word.here, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact arr (o := 0) (n := 8) (by decide) (loop hh.1)
  | once =>
    simp only [Word.here, decide_eq_true_eq] at hh
    exact arr (o := 8) (n := 4) (by decide) (loop hh)
  | flag =>
    simp only [Word.here, decide_eq_true_eq] at hh
    exact arr (o := 16) (n := 1) (by decide) (loop hh)
  | park =>
    simp only [Word.here, Bool.and_eq_true, decide_eq_true_eq] at hh
    have ht := loop hh.1
    have hr := hK.recd (t + 1) (Nat.succ_pos _) ht
    unfold threadBytes at hr
    refine ⟨by simp only [Ctx.adr, Word.size]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, fun i hi ↦ ⟨t + 1, Nat.succ_pos _, ht, ?_⟩⟩
    simp only [Word.size] at hi
    simp only [Ctx.adr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold threadBytes
    exact inRange_at (by omega) (by decide)
  | got => exact ⟨hK.got, fun i hi ↦ inRange_at hi (by decide)⟩
  | slot o =>
    have := hK.own o (ho o rfl)
    refine ⟨by simp only [Ctx.adr, Word.size]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, fun i hi ↦ ⟨o, ho o rfl, inRange_at hi (by decide)⟩⟩

/-- **The word's value**, but for the `Once` word, whose value the reading gives. -/
theorem word_val {d : DataMem} (hs : MemS K t w s d) {x : Word} (hh : x.here s = true) {v : Sym} (hv : x.val s = some v)
    (h7 : x = .once → Bytes d (K.adr t .once) 4 w) : pureS [] v = true ∧ Bytes d (K.adr t x) x.size (v.eval (K.E t w)) := by
  cases x with
  | gen => cases hv; exact ⟨pureS_nil hs.gen.1, hs.gen.2⟩
  | wp => cases hv; exact ⟨rfl, by simp only [Sym.eval]; exact hs.mem.wp⟩
  | len => cases hv; exact ⟨rfl, by simp only [Sym.eval]; exact hs.mem.len⟩
  | hdl =>
    cases hv
    simp only [Word.here, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact ⟨rfl, by simp only [Sym.eval]; exact hs.mem.hdl (t + 1) (Nat.succ_pos _) (hs.cut (.inl hh.1)) (hs.started hh.2 hh.1)⟩
  | once => cases hv; exact ⟨rfl, by simp only [Sym.eval]; exact h7 rfl⟩
  | flag => cases hv
  | park => cases hv
  | got => cases hv; exact ⟨rfl, by simp only [Sym.eval]; exact hs.mem.got⟩
  | slot o =>
    have hm : (o, v) ∈ s.slots := by
      have h : s.slots.lookup o = some v := hv
      clear hv hs hh h7
      generalize s.slots = l at h
      induction l with
      | nil => cases h
      | cons y l ih =>
        obtain ⟨a, b⟩ := y
        rw [List.lookup_cons] at h
        split at h
        · rename_i he
          cases h
          rw [eq_of_beq he]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
    obtain ⟨h1, -, h3⟩ := hs.slots _ hm
    exact ⟨pureS_nil h1, h3⟩

/-! ## One instruction -/

/-- The environment of one instruction from `d`, with the regions `rs`. -/
@[expose] def Ctx.env (K : Ctx) (t : Nat) (w : BitVec 64) (d : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat) (ret : BitVec 64) : Env :=
  { Env.ofMachine d rs (K.v t w) ret with roRegions := ro }

/-- **The executor's start describes the machine state.** -/
theorem match_mk {d : MachineData} (h : RegS K t w s d) {rs : List (BitVec 64 × Nat)} {srs ro : List Nat} {ret : BitVec 64} {lb : List (Label × Nat)}
    {al : List (Sym × Nat × Int)} {kn : List Write} (hrs : RegionsOk srs rs)
    (hlb : AllOf (fun x ↦ (K.env t w d rs ro ret).base x.2 = (Kraken.Labels.label! x.1).toBitVec) lb)
    (hal : AllOf (fun x ↦ x.1.eval (K.env t w d rs ro ret) = (K.env t w d rs ro ret).base x.2.1 + BitVec.ofInt 64 x.2.2) al)
    (hkn : ∀ x ∈ kn, ∀ i < x.n, d.dmem.get? ((K.env t w d rs ro ret).base x.r + BitVec.ofNat 64 (x.off + i)) = some (byteOf (x.v.eval (K.env t w d rs ro ret)) i)) :
    Match (K.env t w d rs ro ret) (mk s srs ro lb al kn) d := by
  have h0 := match_ofMachine_ro (m := d) (regions := rs) (vars := K.v t w) (ret := ret) (ro := ro) (sregions := srs) (known := s.regs) (labels := lb) (bounds := [])
    (aliases := al) hrs (Cfg.allOf_of_forall fun x hx ↦ (h.regs x hx).2.trans (eval_env (E := K.env t w d rs ro ret) rfl (h.regs x hx).1).symm) hlb trivial hal
  refine {
    regs := h0.regs
    flags := ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    regions := h0.regions
    mem := h0.mem
    labels := h0.labels
    bounds := h0.bounds
    aliases := h0.aliases
    outside := h0.outside
    known := hkn
    roRegions := h0.roRegions
    vregs := h0.vregs
    df := h0.df }
  · cases hb; simp only [SBool.eval]; rfl
  · cases hz : s.zf with
    | none => simp only [mk, hz, Option.getD_none, Option.some.injEq] at hb; subst hb; simp only [SBool.eval]; rfl
    | some c =>
      simp only [mk, hz, Option.getD_some, Option.some.injEq] at hb
      subst hb
      exact (h.zf c hz).2.trans (evalB_env (E := K.env t w d rs ro ret) rfl (h.zf c hz).1).symm
  · cases hb; simp only [SBool.eval]; rfl
  · cases hb; simp only [SBool.eval]; rfl

omit [Kraken.Labels] in
theorem wf_nil (d : MachineData) (ro : List Nat) (ret : BitVec 64) : (K.env t w d [] ro ret).WFRo where
  noWrap r b n h := by simp [Ctx.env, Env.ofMachine] at h
  mapped r b n h := by simp [Ctx.env, Env.ofMachine] at h
  disjointOf r r' b b' n n' _ _ h := by simp [Ctx.env, Env.ofMachine] at h

omit [Kraken.Labels] in
theorem one_region {d : MachineData} {a b : BitVec 64} {n n' r : Nat} {ro : List Nat} {ret : BitVec 64}
    (h : (K.env t w d [(a, n)] ro ret).regions[r]? = some (b, n')) : r = 0 ∧ b = a ∧ n' = n := by
  have h : [(a, n)][r]? = some (b, n') := h
  cases r with
  | zero => cases h; exact ⟨rfl, rfl, rfl⟩
  | succ r => simp at h

omit [Kraken.Labels] in
theorem wf_one {d : MachineData} {a : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) (hm : ∀ i < n, (d.dmem.get? (a + BitVec.ofNat 64 i)).isSome)
    (ro : List Nat) (ret : BitVec 64) : (K.env t w d [(a, n)] ro ret).WFRo where
  noWrap r b n' h := by obtain ⟨-, rfl, rfl⟩ := one_region h; exact hn
  mapped r b n' h := by obtain ⟨-, rfl, rfl⟩ := one_region h; exact hm
  disjointOf r r' b b' n1 n2 _ hne h h' := absurd ((one_region h).1.trans (one_region h').1.symm) hne

/-- Memory off the instruction's word. -/
theorem off_one {d d' : MachineData} {a : BitVec 64} {n : Nat} {ro : List Nat} {ret : BitVec 64} {S : SState} (hn : a.toNat + n ≤ 2 ^ 64)
    (hm : Match (K.env t w d [(a, n)] ro ret) S d') {q : BitVec 64} (hq : ¬ InRange a n q) : d'.dmem.get? q = d.dmem.get? q :=
  hm.outside q fun r b n' h ↦ by
    obtain ⟨-, rfl, rfl⟩ := one_region h
    rwa [← inRange_iff hn]

theorem at_one {d d' : MachineData} {a : BitVec 64} {n : Nat} {ro : List Nat} {ret : BitVec 64} {S : SState}
    (hm : Match (K.env t w d [(a, n)] ro ret) S d') {i : Nat} (hi : i < n) :
    d'.dmem.get? (a + BitVec.ofNat 64 i) = memByte (K.env t w d [(a, n)] ro ret) S.mem 0 a i := hm.mem 0 a n rfl i hi

/-- The registers and ZF after a step. -/
theorem upd_ok {E : Env} (hE : E.vars = K.v t w) {S : SState} {d' : MachineData} (hm : Match E S d') : RegS K t w (s.upd S) d' where
  regs x hx := by
    obtain ⟨r, -, hr⟩ := List.mem_filterMap.1 hx
    obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨h1, h2⟩ := cn_ok hv'
    exact ⟨h1, (hm.regs r v hv).trans ((h2 E).symm.trans (eval_env hE h1))⟩
  zf c hc := by
    have hc : S.flags.zf.filter (pureB []) = some c := hc
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hc
    exact ⟨h2, (hm.flags.2.1 c h1).trans (evalB_env hE h2)⟩

/-- **The memory after a step that uses one word.** -/
theorem wrote_ok (hK : K.Ok) {d d' : MachineData} (hs : MemS K t w s d.dmem) {x : Word} (hh : x.here s = true) (ho : ∀ o, x = .slot o → o ∈ K.C.own)
    {ro : List Nat} {ret : BitVec 64} {S : SState} (hm : Match (K.env t w d [(K.adr t x, x.size)] ro ret) S d') {s1 s' : St}
    (h1 : s1.slots = s.slots ∧ s1.gen = s.gen ∧ s1.started = s.started ∧ s1.ph = s.ph) (h : s1.wrote (some x) S.mem = some s') :
    MemS K t w s' d'.dmem ∧ s'.regs = s1.regs ∧ s'.zf = s1.zf ∧ s'.ph = s.ph := by
  obtain ⟨hn, hz⟩ := word_ok hK hs hh ho
  have hs1 : MemS K t w s1 d.dmem := by
    obtain ⟨e1, e2, e3, e4⟩ := h1
    exact ⟨by rw [e1]; exact hs.slots, by rw [e2]; exact hs.gen, hs.mem, by rw [e3, e4]; exact hs.started, by rw [e4]; exact hs.cut, hs.w32,
      by rw [e4]; exact hs.w0⟩
  have hoff := fun q (hq : ¬ InRange (K.adr t x) x.size q) ↦ off_one hn hm hq
  have hin : ∀ q, InRange (K.adr t x) x.size q → K.In x.zone q := fun q hq ↦ by
    have := hz _ hq
    rwa [at_off] at this
  have hkept : ∀ q, (d.dmem.get? q).isSome → (d'.dmem.get? q).isSome := fun q hq ↦ by
    by_cases hr : InRange (K.adr t x) x.size q
    · have := at_one hm hr
      rw [at_off] at this
      rw [this]
      unfold memByte
      split
      · rfl
      · show (d.dmem.get? _).isSome
        rw [at_off]
        exact hq
    · rw [hoff q hr]
      exact hq
  unfold St.wrote at h
  split at h
  · -- Nothing written.
    rename_i hl
    cases h
    refine ⟨hs1.frame hK hkept fun z q _ _ _ ↦ ?_, rfl, rfl, h1.2.2.2⟩
    by_cases hr : InRange (K.adr t x) x.size q
    · have := at_one hm hr
      rw [at_off, hl] at this
      rw [this]
      show d.dmem.get? (K.adr t x + BitVec.ofNat 64 _) = _
      rw [at_off]
    · exact hoff q hr
  · -- The parker word.
    rename_i hx _
    cases hx
    cases h
    refine ⟨hs1.frame hK hkept fun z q hz1 _ hq ↦ hoff q fun hr ↦ hz1 (hK.excl _ _ q hq (hin q hr)), rfl, rfl, h1.2.2.2⟩
  · -- The generation.
    rename_i v hx hl
    cases hx
    obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨p1, p2⟩ := cn_ok hv'
    have hnew : Bytes d'.dmem K.p 8 (v'.eval (K.E t w)) := fun i hi ↦ by
      have := at_one hm (i := i) hi
      rw [hl] at this
      refine this.trans ?_
      have hf : findWrite 0 i [⟨0, 0, 8, v⟩] = some (v, i) := by simp [findWrite, hi]
      unfold memByte
      rw [hf, ← eval_env (E := K.env t w d _ ro ret) rfl (pureS_nil p1), p2]
    have hne : ∀ q, ¬ InRange K.p 8 q → d'.dmem.get? q = d.dmem.get? q := hoff
    have hT : 24 * K.T ≤ 2 ^ 64 := by have := hK.arr; omega
    have oth : ∀ z q, z ≠ .pool → K.In z q → d'.dmem.get? q = d.dmem.get? q := fun z q hz1 hq ↦ hne q fun hr ↦ hz1 (hK.excl _ _ q hq (hin q hr))
    refine ⟨⟨fun y hy ↦ ?_, ⟨p1, hnew⟩, hs1.mem.frame hkept (fun q hq ↦ hne q ?_) (fun q ↦ oth _ q nofun) (fun q ↦ oth _ q nofun) hT,
      fun a b ↦ MemS.once_congr (hs1.cut (.inl b)) hT (fun q ↦ oth _ q nofun) (hs1.started a b), hs1.cut, hs1.w32,
      fun a b ↦ MemS.once_congr (hs1.cut (.inl a)) hT (fun q ↦ oth _ q nofun) (hs1.w0 a b)⟩, rfl, rfl, h1.2.2.2⟩
    · obtain ⟨a, b, c⟩ := hs1.slots y hy
      exact ⟨a, b, c.congr fun i hi ↦ oth .own _ nofun ⟨y.1, b, inRange_at hi (by decide)⟩⟩
    · have := hK.pool
      unfold InRange poolBytes at *
      bv_omega
  · -- An own slot.
    rename_i o v hx hl
    cases hx
    obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨p1, p2⟩ := cn_ok hv'
    have ho' := ho o rfl
    have hnew : Bytes d'.dmem (K.F + BitVec.ofNat 64 o) 8 (v'.eval (K.E t w)) := fun i hi ↦ by
      have := at_one hm (i := i) hi
      rw [hl] at this
      refine this.trans ?_
      have hf : findWrite 0 i [⟨0, 0, 8, v⟩] = some (v, i) := by simp [findWrite, hi]
      unfold memByte
      rw [hf, ← eval_env (E := K.env t w d _ ro ret) rfl (pureS_nil p1), p2]
    have hne : ∀ q, ¬ InRange (K.F + BitVec.ofNat 64 o) 8 q → d'.dmem.get? q = d.dmem.get? q := hoff
    have hT : 24 * K.T ≤ 2 ^ 64 := by have := hK.arr; omega
    have oth : ∀ z q, z ≠ .own → K.In z q → d'.dmem.get? q = d.dmem.get? q := fun z q hz1 hq ↦ hne q fun hr ↦ hz1 (hK.excl _ _ q hq (hin q hr))
    refine ⟨⟨fun y hy ↦ ?_, ⟨hs1.gen.1, hs1.gen.2.congr fun i hi ↦ oth .pool _ nofun (inRange_at (Nat.lt_of_lt_of_le hi (by decide)) (by decide))⟩,
      hs1.mem.frame hkept (fun q hq ↦ oth .pool q nofun ?_) (fun q ↦ oth _ q nofun) (fun q ↦ oth _ q nofun) hT,
      fun a b ↦ MemS.once_congr (hs1.cut (.inl b)) hT (fun q ↦ oth _ q nofun) (hs1.started a b), hs1.cut, hs1.w32,
      fun a b ↦ MemS.once_congr (hs1.cut (.inl a)) hT (fun q ↦ oth _ q nofun) (hs1.w0 a b)⟩, rfl, rfl, h1.2.2.2⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨p1, ho', hnew⟩
      · obtain ⟨hy, hne'⟩ := List.mem_filter.1 hy
        obtain ⟨a, b, c⟩ := hs1.slots y hy
        have hne' : y.1 ≠ o := of_decide_eq_true hne'
        refine ⟨a, b, c.congr fun i hi ↦ hne _ fun hr ↦ ?_⟩
        have n1 := hK.own _ b
        have n2 := hK.own _ ho'
        have := hK.sep _ b _ ho' hne'
        rw [inRange_iff (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega), BitVec.add_assoc, ← BitVec.ofNat_add] at hr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hr
        omega
    · show InRange K.p poolBytes q
      have := hK.pool
      unfold InRange poolBytes at *
      bv_omega
  · cases h

end

end ProverAsm.Runtime.Open
