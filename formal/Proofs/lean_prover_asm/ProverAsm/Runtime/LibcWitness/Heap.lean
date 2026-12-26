module

public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.Bytes

/-!
# The witness's runtime

`wrt S`: the runtime of the witness's C library, with `S` bytes of stack for each call. Its invariant
(`HeapInv`) says that the bump word at `bumpAddr` holds `h`, a multiple of 16 in the heap; the
runtime owns the bump word and the 8 bytes after it (`thrW`), every heap byte from `h` on (all of them mapped) and the header of every
block ever handed out (the 8 bytes below it, holding its size; each block lies below `h`), and
**nothing else**. The headers are found from the heap's start on, each block's size giving the next
one's place (`Walk`), so memory alone says what the runtime owns (`HeapInv.own_iff`): no two states of
the runtime fit one memory with different bytes in `own`. The invariant also says where the
threads' blocks of thread-local storage and their records are (`wtls`, `wthr`), by the word at `thrW`, and what the library owns of worker `1`'s
thread (`Thr`): its `CURRENT` and its start block, until `malloc` hands that block out. It reads memory only where the runtime owns it, so it survives every write elsewhere.
`TOPOLOGY` and `POOL` are the program's statics, not the runtime's.

An allocation of `n` bytes at `h` hands out `q = h + 16`, its header at `h + 8`, and moves the
bump word up to `h + 16 + n` rounded up to 16 (`bumpNext`): `grant σ q n` is the state after, the
block no longer the runtime's and now live, the bytes around it that fill the 16-byte grid
(`Pad`) nobody's.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

@[expose] public section

/-- The bump word's address. -/
abbrev bumpW : BitVec 64 := BitVec.ofNat 64 bumpAddr

/-- `TOPOLOGY`'s and `POOL`'s addresses in the witness host. -/
abbrev topoW : BitVec 64 := 0x8000#64
abbrev poolW : BitVec 64 := 0x8800#64

/-- `GLOBAL_PANIC_COUNT`'s address in the witness host, outside the runtime's memory. -/
abbrev panicW : BitVec 64 := 0x9800#64

/-- The runtime's GOT slots' address in the witness host, outside the runtime's memory. -/
abbrev gotW : BitVec 64 := 0xA000#64

theorem toNat_rsv {b : BitVec 64} {i : Nat} (hb : b.toNat + i < 2 ^ 64) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ hb

/-- Byte `i` of the `n` bytes from `a` is one of them. -/
theorem inRange_ofNat {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
  omega

/-- The bump value after an allocation of `n` bytes at `h`. -/
def bumpNext (h n : Nat) : Nat := (h + 16 + n + 15) / 16 * 16

/-- **The blocks from `a` to `h`**, in memory `d`: each has its size `n` in the 8 bytes at its start plus 8, and the
next one starts at `bumpNext`. `hs` lists the headers' addresses. -/
inductive Walk (d : DataMem) (h : Nat) : Nat → List Nat → Prop
  | nil : Walk d h h []
  | cons {a n : Nat} {hs : List Nat} (hw : WordAt d (BitVec.ofNat 64 (a + 8)) 8 n) (hle : bumpNext a n ≤ h)
      (rest : Walk d h (bumpNext a n) hs) : Walk d h a ((a + 8) :: hs)

/-- A byte of one of the headers `hs`. -/
def InHdr (hs : List Nat) (p : BitVec 64) : Prop := ∃ a ∈ hs, InRange (BitVec.ofNat 64 a) 8 p

theorem lt_bumpNext (a n : Nat) : a + 16 ≤ bumpNext a n := by unfold bumpNext; omega

/-- Each header is between the walk's ends. -/
theorem Walk.bounds {d : DataMem} {h a : Nat} {hs : List Nat} (w : Walk d h a hs) :
    ∀ b ∈ hs, a + 8 ≤ b ∧ b + 8 ≤ h := by
  induction w with
  | nil => exact fun _ hb => nomatch hb
  | @cons a n hs _ hle _ ih =>
    intro b hb
    have := lt_bumpNext a n
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := ih b hb
      omega

/-- A header's byte is between the bounds of the headers. -/
theorem InHdr.addr {hs : List Nat} {a h : Nat} (hb : ∀ b ∈ hs, a + 8 ≤ b ∧ b + 8 ≤ h) (hh : h < 2 ^ 64)
    {p : BitVec 64} (hp : InHdr hs p) : a + 8 ≤ p.toNat ∧ p.toNat < h := by
  obtain ⟨b, hbs, hp⟩ := hp
  have := hb b hbs
  have e : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat]; omega
  rw [Sym.inRange_iff (by rw [e]; omega), e] at hp
  omega

/-- The walk's memory is its headers'. -/
theorem Walk.frame {d d' : DataMem} {h a : Nat} {hs : List Nat} (w : Walk d h a hs)
    (he : ∀ p, InHdr hs p → d'.get? p = d.get? p) : Walk d' h a hs := by
  induction w with
  | nil => exact .nil
  | @cons a n hs hw hle _ ih =>
    refine .cons (hw.of_agree fun i hi => he _ ⟨a + 8, List.mem_cons_self, ?_⟩) hle
      (ih fun p ⟨b, hb, hp⟩ => he p ⟨b, List.mem_cons_of_mem _ hb, hp⟩)
    exact inRange_ofNat hi (by decide)

/-- One memory has one walk. -/
theorem Walk.unique {d : DataMem} {h a : Nat} {hs hs' : List Nat} (w : Walk d h a hs) (w' : Walk d h a hs') :
    hs = hs' := by
  induction w generalizing hs' with
  | nil =>
    cases w' with
    | nil => rfl
    | @cons _ n _ _ hle _ => have := lt_bumpNext h n; omega
  | @cons a n hs hw hle _ ih =>
    cases w' with
    | nil => have := lt_bumpNext h n; omega
    | cons hw' _ rest' =>
      obtain rfl := hw.2.symm.trans hw'.2
      rw [ih rest']

/-- One block more at the walk's end. -/
theorem Walk.snoc {d d' : DataMem} {h a n : Nat} {hs : List Nat} (w : Walk d h a hs)
    (he : ∀ p, InHdr hs p → d'.get? p = d.get? p)
    (hw : WordAt d' (BitVec.ofNat 64 (h + 8)) 8 n) : Walk d' (bumpNext h n) a (hs ++ [h + 8]) := by
  induction w with
  | nil => exact .cons hw (Nat.le_refl _) .nil
  | @cons a k hs hwk hle _ ih =>
    refine .cons (hwk.of_agree fun i hi => he _ ⟨a + 8, List.mem_cons_self, ?_⟩)
      (by have := lt_bumpNext h n; omega) (ih fun p ⟨b, hb, hp⟩ => he p ⟨b, List.mem_cons_of_mem _ hb, hp⟩)
    exact inRange_ofNat hi (by decide)

/-- The address of the word that says where the workers' records are, after the bump word. -/
abbrev thrW : BitVec 64 := 0x10000008#64

/-- Each thread's block of thread-local storage, where the word at `thrW` is `v`: the dispatcher's at `tlsBase`, worker `1`'s 64 bytes
above `v`. -/
def wtls (v i : Nat) : BitVec 64 := BitVec.ofNat 64 (if i = 0 then tlsBase else if i = 1 ∧ v ≠ 0 then v + 64 else 0)

/-- Each worker's record, where the word at `thrW` is `v`: worker `1`'s at `v`. -/
def wthr (v i : Nat) : BitVec 64 := BitVec.ofNat 64 (v + 0x200 * (i - 1))

/-- A range of the heap, by address. -/
theorem rgN {A n : Nat} {q : BitVec 64} (h : InRange (BitVec.ofNat 64 A) n q) (hA : A + n < 2 ^ 64) :
    A ≤ q.toNat ∧ q.toNat < A + n := by
  have e : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  rw [Sym.inRange_iff (by rw [e]; omega), e] at h
  exact h

theorem rgN' {A n : Nat} {q : BitVec 64} (h : A ≤ q.toNat ∧ q.toNat < A + n) (hA : A + n < 2 ^ 64) :
    InRange (BitVec.ofNat 64 A) n q := by
  have e : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  rw [Sym.inRange_iff (by rw [e]; omega), e]
  exact h

/-- A word whose bytes stay, by address. -/
theorem wnum {A n v : Nat} {d d' : DataMem} (hw : WordAt d (BitVec.ofNat 64 A) n v) (hA : A + n < 2 ^ 64)
    (he : ∀ p : BitVec 64, A ≤ p.toNat → p.toNat < A + n → d'.get? p = d.get? p) : WordAt d' (BitVec.ofNat 64 A) n v :=
  hw.of_agree fun i hi => by
    have := rgN (inRange_ofNat (a := BitVec.ofNat 64 A) hi (by omega)) hA
    exact he _ this.1 this.2

theorem InHdr.append {xs hs : List Nat} {p : BitVec 64} : InHdr (xs ++ hs) p ↔ InHdr xs p ∨ InHdr hs p := by
  unfold InHdr
  constructor
  · rintro ⟨a, ha, hp⟩
    exact (List.mem_append.mp ha).imp (fun h => ⟨a, h, hp⟩) fun h => ⟨a, h, hp⟩
  · rintro (⟨a, ha, hp⟩ | ⟨a, ha, hp⟩)
    · exact ⟨a, List.mem_append_left _ ha, hp⟩
    · exact ⟨a, List.mem_append_right _ ha, hp⟩

/-- What the library owns of worker `1`'s thread, by the address `v` of its record and the size `n` in its start block's header, in pieces of 8 bytes:
its `CURRENT`, and the start block (32 bytes at `v + 336`) while no caller has it (`n = 32`). -/
def pieces (v n : Nat) : List Nat := if n = 32 then [v + 216, v + 336, v + 344, v + 352, v + 360] else [v + 216]

theorem pieces_iff {v : Nat} (hv : v + 368 < 2 ^ 64) {p : BitVec 64} : InHdr (pieces v 32) p ↔
    (v + 216 ≤ p.toNat ∧ p.toNat < v + 224) ∨ (v + 336 ≤ p.toNat ∧ p.toNat < v + 368) := by
  constructor
  · rintro ⟨a, ha, hp⟩
    simp only [pieces, ite_true, List.mem_cons, List.not_mem_nil, or_false] at ha
    have hp := rgN hp (by omega)
    omega
  · intro hp
    have : (v + 216 ≤ p.toNat ∧ p.toNat < v + 216 + 8) ∨ (v + 336 ≤ p.toNat ∧ p.toNat < v + 336 + 8) ∨ (v + 344 ≤ p.toNat ∧ p.toNat < v + 344 + 8) ∨
      (v + 352 ≤ p.toNat ∧ p.toNat < v + 352 + 8) ∨ (v + 360 ≤ p.toNat ∧ p.toNat < v + 360 + 8) := by omega
    rcases this with h | h | h | h | h
    · exact ⟨_, by simp [pieces], rgN' h (by omega)⟩
    · exact ⟨v + 336, by simp [pieces], rgN' h (by omega)⟩
    · exact ⟨v + 344, by simp [pieces], rgN' h (by omega)⟩
    · exact ⟨v + 352, by simp [pieces], rgN' h (by omega)⟩
    · exact ⟨v + 360, by simp [pieces], rgN' h (by omega)⟩

theorem pieces_ne {v n : Nat} (hn : n ≠ 32) (hv : v + 368 < 2 ^ 64) {p : BitVec 64} : InHdr (pieces v n) p ↔ v + 216 ≤ p.toNat ∧ p.toNat < v + 224 := by
  constructor
  · rintro ⟨a, ha, hp⟩
    simp only [pieces, hn, ite_false, List.mem_cons, List.not_mem_nil, or_false] at ha
    have hp := rgN hp (by omega)
    omega
  · exact fun hp => ⟨v + 216, by simp [pieces, hn], rgN' hp (by omega)⟩

/-- **Worker `1`'s thread exists**, its record at `v`, in the heap up to `h` with the headers `hs`; the library owns the pieces `xs`. `c` is its `CURRENT`:
`0` while it is PENDING, else the record's address plus `16`. Its start block is the 32 bytes at `v + 336`, `n` its header's size. While the thread is pending
the block is the library's, its first word is the record's address, and `arg` is its address. After that nothing is said of `arg`, and `malloc` may have given
the block to a caller (`n ≠ 32`). -/
def Made (σ : RtState) (d : DataMem) (h v : Nat) (hs xs : List Nat) : Prop :=
  heapStart ≤ v ∧ v + 368 ≤ h ∧ v % 16 = 0 ∧ v + 328 ∈ hs ∧ (∀ a ∈ hs, a + 8 ≤ v + 64 ∨ a = v + 328 ∨ v + 368 ≤ a) ∧
    ∃ c n, WordAt d (BitVec.ofNat 64 (v + 216)) 8 c ∧ WordAt d (BitVec.ofNat 64 (v + 328)) 8 n ∧ (c = 0 ∨ c = v + 16) ∧
      (c = 0 → n = 32 ∧ WordAt d (BitVec.ofNat 64 (v + 336)) 8 v ∧ σ.arg 1 = BitVec.ofNat 64 (v + 336)) ∧
      (n = 32 → Mapped d (BitVec.ofNat 64 (v + 336)) 32 ∧ ∀ b ∈ σ.live, b.1.toNat ≤ v + 64 ∨ v + 384 ≤ b.1.toNat) ∧ xs = pieces v n

/-- The threads that the library lists: with `0` in the word at `thrW`, none but the dispatcher's; else worker `1`'s. -/
def Thr (σ : RtState) (d : DataMem) (h v : Nat) (hs xs : List Nat) : Prop :=
  σ.tls = wtls v ∧ σ.thr = wthr v ∧ ((v = 0 ∧ xs = []) ∨ Made σ d h v hs xs)

theorem Thr.bounds {σ : RtState} {d : DataMem} {h v : Nat} {hs xs : List Nat} (t : Thr σ d h v hs xs) :
    ∀ a ∈ xs, heapStart + 8 ≤ a ∧ a + 8 ≤ h := by
  obtain ⟨-, -, ⟨-, rfl⟩ | ⟨h1, h2, -, -, -, c, n, -, -, -, -, -, rfl⟩⟩ := t
  · exact fun _ ha => nomatch ha
  · intro a ha
    unfold pieces at ha
    split at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega

theorem Thr.frame {σ : RtState} {d d' : DataMem} {h v : Nat} {hs xs : List Nat} (hh : h < 2 ^ 64) (t : Thr σ d h v hs xs)
    (he : ∀ p, InHdr (xs ++ hs) p → d'.get? p = d.get? p) : Thr σ d' h v hs xs := by
  obtain ⟨t1, t2, t3 | ⟨h1, h2, h3, h4, h5, c, n, w1, w2, h6, h7, h8, rfl⟩⟩ := t
  · exact ⟨t1, t2, .inl t3⟩
  refine ⟨t1, t2, .inr ⟨h1, h2, h3, h4, h5, c, n, wnum w1 (by omega) fun p p1 p2 => he p (InHdr.append.2 (.inl ?_)),
    wnum w2 (by omega) fun p p1 p2 => he p (InHdr.append.2 (.inr ⟨_, h4, rgN' ⟨p1, p2⟩ (by omega)⟩)), h6, fun hc => ?_, fun hn => ?_, rfl⟩⟩
  · refine ⟨v + 216, ?_, rgN' ⟨p1, p2⟩ (by omega)⟩
    unfold pieces; split <;> simp
  · obtain ⟨rfl, w3, h9⟩ := h7 hc
    exact ⟨rfl, wnum w3 (by omega) fun p p1 p2 => he p (InHdr.append.2 (.inl ((pieces_iff (by omega)).2 (.inr (by omega))))), h9⟩
  · subst hn
    refine ⟨fun i hi => ?_, (h8 rfl).2⟩
    have := rgN (inRange_ofNat (a := BitVec.ofNat 64 (v + 336)) hi (by decide)) (by omega)
    rw [he _ (InHdr.append.2 (.inl ((pieces_iff (by omega)).2 (.inr (by omega)))))]
    exact (h8 rfl).1 i hi

/-- One header more, and live blocks from the old ones or above `h`. -/
theorem Thr.mono {σ σ' : RtState} {d : DataMem} {h h' v a : Nat} {hs xs : List Nat} (t : Thr σ d h v hs xs) (hh : h ≤ h') (ha : h ≤ a)
    (e1 : σ'.tls = σ.tls) (e2 : σ'.thr = σ.thr) (e3 : σ'.arg = σ.arg) (hl : ∀ b ∈ σ'.live, b ∈ σ.live ∨ h + 16 ≤ b.1.toNat) :
    Thr σ' d h' v (hs ++ [a]) xs := by
  obtain ⟨t1, t2, t3 | ⟨h1, h2, h3, h4, h5, c, n, w1, w2, h6, h7, h8, h9⟩⟩ := t
  · exact ⟨e1.trans t1, e2.trans t2, .inl t3⟩
  refine ⟨e1.trans t1, e2.trans t2, .inr ⟨h1, by omega, h3, List.mem_append_left _ h4, fun x hx => ?_, c, n, w1, w2, h6, by rw [e3]; exact h7,
    fun hn => ⟨(h8 hn).1, fun b hb => ?_⟩, h9⟩⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h5 x hx
    · obtain rfl := List.mem_singleton.mp hx
      omega
  · rcases hl b hb with hb | hb
    · exact (h8 hn).2 b hb
    · omega

/-- Fewer live blocks. -/
theorem Thr.sub {σ σ' : RtState} {d : DataMem} {h v : Nat} {hs xs : List Nat} (t : Thr σ d h v hs xs)
    (e1 : σ'.tls = σ.tls) (e2 : σ'.thr = σ.thr) (e3 : σ'.arg = σ.arg) (hl : ∀ b ∈ σ'.live, b ∈ σ.live) : Thr σ' d h v hs xs := by
  obtain ⟨t1, t2, t3 | ⟨h1, h2, h3, h4, h5, c, n, w1, w2, h6, h7, h8, h9⟩⟩ := t
  · exact ⟨e1.trans t1, e2.trans t2, .inl t3⟩
  exact ⟨e1.trans t1, e2.trans t2, .inr ⟨h1, h2, h3, h4, h5, c, n, w1, w2, h6, by rw [e3]; exact h7,
    fun hn => ⟨(h8 hn).1, fun b hb => (h8 hn).2 b (hl b hb)⟩, h9⟩⟩

/-- A state that names no worker: the library lists none. -/
theorem Thr.none {σ : RtState} {d : DataMem} {h v : Nat} {hs xs : List Nat} (hh : h < 2 ^ 64) (t : Thr σ d h v hs xs) (h0 : σ.tls 1 = 0) :
    v = 0 ∧ xs = [] := by
  obtain ⟨t1, -, t3 | ⟨h1, h2, -⟩⟩ := t
  · exact t3
  have hS : heapStart = 0x10000010 := rfl
  rw [t1, wtls] at h0
  have := congrArg BitVec.toNat h0
  simp only [show (1 : Nat) ≠ 0 by decide, ite_false, show v ≠ 0 by omega, ne_eq, not_false_eq_true, and_self, ite_true, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
  omega

/-- The heap's state at bump value `h`. -/
structure HeapInv (σ : RtState) (d : DataMem) (h : Nat) : Prop where
  bump : WordAt d bumpW 8 h
  lo : heapStart ≤ h
  hi : h ≤ heapEnd
  al : h % 16 = 0
  ownBump : ∀ i < 16, σ.own (bumpW + BitVec.ofNat 64 i)
  free : ∀ p : BitVec 64, h ≤ p.toNat → p.toNat < heapEnd → σ.own p ∧ (d.get? p).isSome
  live : ∀ b ∈ σ.live, heapStart + 16 ≤ b.1.toNat ∧ b.1.toNat ≤ h ∧
    WordAt d (b.1 - 8#64) 8 b.2 ∧ ∀ i < 8, σ.own (b.1 - 8#64 + BitVec.ofNat 64 i)
  owns : ∃ hs xs v, Walk d h heapStart hs ∧ WordAt d thrW 8 v ∧ Thr σ d h v hs xs ∧
    ∀ p, σ.own p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr (xs ++ hs) p

theorem HeapInv.threads {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) :
    ∃ v, WordAt d thrW 8 v ∧ σ.tls = wtls v ∧ σ.thr = wthr v :=
  let ⟨_, _, v, _, hv, ⟨t1, t2, _⟩, _⟩ := hi.owns
  ⟨v, hv, t1, t2⟩

/-- The headers and the thread's pieces lie in the heap below `h`. -/
theorem all_bounds {σ : RtState} {d : DataMem} {h v : Nat} {hs xs : List Nat} (w : Walk d h heapStart hs) (t : Thr σ d h v hs xs) :
    ∀ a ∈ xs ++ hs, heapStart + 8 ≤ a ∧ a + 8 ≤ h := fun a ha =>
  (List.mem_append.mp ha).elim (t.bounds a) (w.bounds a)

/-- The word at `thrW` is the runtime's. -/
theorem HeapInv.ownThr {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) {i : Nat} (h8 : i < 8) :
    σ.own (thrW + BitVec.ofNat 64 i) := by
  have := hi.ownBump (8 + i) (by omega)
  rwa [← addr_add, show bumpW + BitVec.ofNat 64 8 = thrW by decide] at this

/-- The dispatcher's block of thread-local storage is at `tlsBase`. -/
theorem HeapInv.tls0 {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) : σ.tls 0 = BitVec.ofNat 64 tlsBase := by
  obtain ⟨v, -, ht, -⟩ := hi.threads
  rw [ht]; rfl

/-- **Memory says what the runtime owns**: two states of the runtime that fit one memory own the same bytes. -/
theorem HeapInv.own_iff {σ σ' : RtState} {d : DataMem} {h h' : Nat} (hi : HeapInv σ d h) (hi' : HeapInv σ' d h')
    (p : BitVec 64) : σ.own p ↔ σ'.own p := by
  obtain rfl : h = h' := hi.bump.2.symm.trans hi'.bump.2
  have hE : h < 2 ^ 64 := Nat.lt_of_le_of_lt hi.hi (by decide)
  obtain ⟨hs, xs, v, w, hv, ⟨-, -, t⟩, ho⟩ := hi.owns
  obtain ⟨hs', xs', v', w', hv', ⟨-, -, t'⟩, ho'⟩ := hi'.owns
  obtain rfl := w.unique w'
  obtain rfl := hv.2.symm.trans hv'.2
  have hS : heapStart = 0x10000010 := rfl
  have : xs = xs' := by
    rcases t with ⟨rfl, rfl⟩ | ⟨h1, -, -, -, -, c, n, -, w2, -, -, -, rfl⟩ <;>
      rcases t' with ⟨h0, rfl⟩ | ⟨h1', -, -, -, -, c', n', -, w2', -, -, -, rfl⟩
    · rfl
    · omega
    · omega
    · rw [w2.2.symm.trans w2'.2]
  rw [ho, ho', this]

theorem HeapInv.frame {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h)
    (he : ∀ p, σ.own p → d'.get? p = d.get? p) : HeapInv σ d' h where
  bump := hi.bump.of_agree fun i hi' => he _ (hi.ownBump i (by omega))
  lo := hi.lo
  hi := hi.hi
  al := hi.al
  ownBump := hi.ownBump
  free p h1 h2 := by
    obtain ⟨ho, hm⟩ := hi.free p h1 h2
    exact ⟨ho, by rw [he p ho]; exact hm⟩
  live b hb := by
    obtain ⟨h1, h2, h3, h4⟩ := hi.live b hb
    exact ⟨h1, h2, h3.of_agree fun i hi' => he _ (h4 i hi'), h4⟩
  owns := by
    obtain ⟨hs, xs, v, w, hv, t, ho⟩ := hi.owns
    have hE : h < 2 ^ 64 := Nat.lt_of_le_of_lt hi.hi (by decide)
    exact ⟨hs, xs, v, w.frame (fun p hp => he p ((ho p).2 (.inr (.inr (InHdr.append.2 (.inr hp)))))), hv.of_agree fun i hi' => he _ (hi.ownThr hi'),
      t.frame hE fun p hp => he p ((ho p).2 (.inr (.inr hp))), ho⟩

/-- **The record law**: a state that names worker `1` names its real record, by its `CURRENT`, or, while that is `0`, by its start block. -/
theorem HeapInv.record {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) {i : Nat} (h0 : 0 < i) (hn : σ.tls i ≠ 0) : ThreadRec 0x98#64 σ d i := by
  obtain ⟨hs, xs, v, w, hv, ⟨t1, t2, t3⟩, ho⟩ := hi.owns
  have hhi : h ≤ 0x20000000 := hi.hi
  rw [t1, wtls, ite_eq_right (by omega)] at hn
  split at hn
  rotate_left
  · exact absurd rfl hn
  next hc =>
  obtain ⟨rfl, hv0⟩ := hc
  obtain ⟨h1, h2, -, -, -, c, n, w1, w2, h6, h7, -, rfl⟩ := t3.resolve_left fun h => hv0 h.1
  have ec : σ.tls 1 + 0x98#64 = BitVec.ofNat 64 (v + 216) := by
    rw [t1, wtls, ite_eq_right (by decide), ite_eq_left ⟨rfl, hv0⟩]
    exact (BitVec.ofNat_add (v + 64) 152).symm
  have er : σ.thr 1 = BitVec.ofNat 64 v := by rw [t2, wthr]; simp
  have own : ∀ q : BitVec 64, InHdr (pieces v n) q → σ.own q := fun q hq => (ho q).2 (.inr (.inr (InHdr.append.2 (.inl hq))))
  unfold ThreadRec
  rw [ec, er]
  refine ⟨fun q hq => own q ⟨v + 216, by unfold pieces; split <;> simp, hq⟩, c, w1, fun hc => ?_, fun hc => ?_⟩
  · rw [h6.resolve_left hc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  · obtain ⟨rfl, w3, ha⟩ := h7 hc
    rw [ha]
    refine ⟨fun q hq => own q ⟨v + 336, by simp [pieces], hq⟩, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact w3

/-- **The witness's runtime**, `S` bytes of stack for each call. -/
def wrt (S : Nat) : Runtime where
  budget := S
  Inv σ d := ∃ h, HeapInv σ d h
  inv_frame _ _ _ := fun ⟨h, hi⟩ he => ⟨h, hi.frame he⟩
  current := 0x98#64
  pre _ := True
  inv_rec _ _ := fun ⟨_, hi⟩ _ h0 hn => hi.record h0 hn
  inv_tls _ _ _ := fun ⟨_, hi⟩ ⟨_, hi'⟩ i _ _ => by
    obtain ⟨v, hw, h1, h2⟩ := hi.threads
    obtain ⟨v', hw', h1', h2'⟩ := hi'.threads
    obtain rfl := hw.2.symm.trans hw'.2
    rw [h1, h1', h2, h2']
    exact ⟨rfl, rfl⟩

/-- The bytes that an allocation of `n` bytes at `q` leaves to nobody: the 8 below the block's header, and those from
the block's end to the next multiple of 16. -/
def Pad (q : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  (q.toNat ≤ p.toNat + 16 ∧ p.toNat + 8 < q.toNat) ∨ (q.toNat + n ≤ p.toNat ∧ p.toNat < (q.toNat + n + 15) / 16 * 16)

/-- The state after handing out the `n` bytes at `q`. -/
def grant (σ : RtState) (q : BitVec 64) (n : Nat) : RtState :=
  ⟨fun p => σ.own p ∧ ¬ InRange q n p ∧ ¬ Pad q n p, (q, n) :: σ.live, σ.tls, σ.thr, σ.arg⟩

/-- What the runtime owns after an allocation of `n` bytes at `h`, by address. -/
theorem own_grant {o : BitVec 64 → Prop} {h n : Nat} {hs : List Nat} (hlo : heapStart ≤ h) (hal : h % 16 = 0)
    (hn : bumpNext h n ≤ heapEnd) (hb : ∀ a ∈ hs, heapStart + 8 ≤ a ∧ a + 8 ≤ h)
    (ho : ∀ p, o p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr hs p) (p : BitVec 64) :
    (o p ∧ ¬ InRange (BitVec.ofNat 64 (h + 16)) n p ∧ ¬ Pad (BitVec.ofNat 64 (h + 16)) n p) ↔
      InRange bumpW 16 p ∨ (bumpNext h n ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr (hs ++ [h + 8]) p := by
  have hlt := lt_bumpNext h n
  unfold bumpNext heapEnd at *
  unfold heapStart at *
  have hq : (BitVec.ofNat 64 (h + 16)).toNat = h + 16 := by rw [BitVec.toNat_ofNat]; omega
  have hq8 : (BitVec.ofNat 64 (h + 8)).toNat = h + 8 := by rw [BitVec.toNat_ofNat]; omega
  have hbw : bumpW.toNat = 0x10000000 := rfl
  unfold Pad
  rw [ho, Sym.inRange_iff (x := bumpW) (by rw [hbw]; omega), Sym.inRange_iff (x := BitVec.ofNat 64 (h + 16)) (by rw [hq]; omega), hq, hbw]
  have hsn : InHdr (hs ++ [h + 8]) p ↔ InHdr hs p ∨ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) := by
    unfold InHdr
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨a, ha | rfl, hp⟩
      · exact .inl ⟨a, ha, hp⟩
      · rw [Sym.inRange_iff (by rw [hq8]; omega), hq8] at hp
        exact .inr (by omega)
    · rintro (⟨a, ha, hp⟩ | hp)
      · exact ⟨a, .inl ha, hp⟩
      · exact ⟨h + 8, .inr rfl, by rw [Sym.inRange_iff (by rw [hq8]; omega), hq8]; omega⟩
  rw [hsn]
  by_cases hh : InHdr hs p
  · have := hh.addr hb (by omega)
    simp only [hh, or_true, true_or, true_and, iff_true]
    omega
  · simp only [hh, or_false, false_or]
    omega

/-! ## Bytes and words -/

theorem byteOf_eq (x : BitVec 64) (i : Nat) : byteOf x i = UInt8.ofNat (x.toNat / 256 ^ i) := by
  rw [byteOf, Nat.pow_mul]

/-- The 8 bytes of a value written little-endian are its word. -/
theorem wordAt_of_byteOf {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (byteOf x))) : WordAt d a 8 x.toNat :=
  wordAt_of_digits (by have := x.isLt; simpa using this) fun i hi => by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, byteOf_eq]

/-- An environment's load of 8 bytes that hold the word `v`. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- Two intervals that do not wrap and share no address are apart, the second nonempty and the
first's start apart from it even when it is empty. -/
theorem apart_of_disjoint {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (hn' : 0 < n') (h : ∀ i < max n 1, ∀ j < n', a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    Apart a n b n' := by
  unfold NoWrap at ha hb
  have := hb
  unfold Apart
  apply Classical.byContradiction
  intro hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · apply h (b.toNat - a.toNat) (by omega) 0 hn'
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 (by omega) (a.toNat - b.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

end

end ProverAsm.Runtime.LibcWitness
