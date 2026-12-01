module

public import X86.Cfg.ConcLiftRView

/-!
# The concurrent allocator's outcomes are `Alloc.Libc`'s: views, and `malloc`, `calloc`, `posix_memalign`

`EndConcLibc.allocOracle_libc`: an outcome of the multithreaded statement's allocator (`allocOracleA`, guarded by
`AllocGuard`, as `endOracle` has it before its `errno` writes) in which the caller returns is an outcome of the host's
contract at the function's label under `Alloc.Libc`, on single-thread views of the caller (`Views`): outside the
allocator model's registry, the view before is the machine's memory, the view after the machine's memory on the bytes
that were data memory or lie in a block the call made live (other bytes the machine maps are not the program's), the
registries the views encode are the machine's, and new blocks lie apart from the registry. A view may leave out a set of
bytes (`Views`'s `X`: the caller's `errno`, libc's state outside the single-thread machine's data memory), so a run of
the single-thread machine under `Alloc.Libc` covers every allocator call of the concurrent one, its `errno` writes
included (`EndOracleFacts.allocOracle_libc_end`). Abort is an outcome of both (`Contract.aborts`).
-/

namespace X86.Conc

open X86.Alloc X86.AllocModel Std

@[expose] public section

/-- A byte in a block live after the call whose entry the call changed. -/
def NewIn (σ σ' : CState) (p : BitVec 64) : Prop := ∃ q n, σ'.live q = some n ∧ σ.live q ≠ some n ∧ InRange q n p

theorem inRange_split {r p : BitVec 64} {s : Nat}
    (h1 : InRange (r - BitVec.ofNat 64 s) (s + 8) p) (h2 : ¬ InRange (r - BitVec.ofNat 64 s) s p) : InRange r 8 p := by
  unfold InRange at *
  bv_omega

theorem word_of_bytesAt {d : DataMem} {p a : BitVec 64} (h : BytesAt d p (Int.toBytes 8 (a.toNat : Int))) :
    word d p = a := by
  unfold word
  rw [Sym.loadInt_of_get? d p 8 (fun i ↦ (Int.toBytes 8 (a.toNat : Int))[i]!) fun i hi ↦ by
    rw [h i (by rw [Int.toBytes_length]; exact hi),
      getElem!_pos (Int.toBytes 8 (a.toNat : Int)) i (by rw [Int.toBytes_length]; exact hi)]]
  have e : (List.range 8).map (fun i ↦ (Int.toBytes 8 (a.toNat : Int))[i]!) = Int.toBytes 8 (a.toNat : Int) := by
    apply List.ext_getElem (by simp [Int.toBytes_length])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact getElem!_pos (Int.toBytes 8 (a.toNat : Int)) i h2
  rw [e, ofBytes_toBytes, Option.getD_some, Int.take,
    Int.emod_eq_of_lt (by omega) (by have := a.isLt; omega), BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- The new bytes of a call that makes one block live, and changes no other entry but drops. -/
theorem newIn_of {σ σ' : CState} {q : BitVec 64} (hkeep : ∀ r, r ≠ q → σ'.live r = σ.live r ∨ σ'.live r = none)
    {x : BitVec 64} (h : NewIn σ σ' x) : ∃ n, σ'.live q = some n ∧ InRange q n x := by
  obtain ⟨r, n, hl, hne, hx⟩ := h
  by_cases hr : r = q
  · subst hr; exact ⟨n, hl, hx⟩
  · rcases hkeep r hr with e | e
    · rw [e] at hl; exact absurd hl hne
    · rw [e] at hl; cases hl

theorem fs_kept {t t' : Thread} (h : t'.fs = t.fs) {d d' : DataMem} :
    ({ t'.cpu with dmem := d' } : MachineData).regs.fsBase = ({ t.cpu with dmem := d } : MachineData).regs.fsBase :=
  UInt64.toBitVec_inj.mp h

variable [AllocModel]

/-- **Single-thread views** `d`, `d'` of a call from `σ` to `σ'` without the bytes `X` (the caller's `errno`, libc's
state outside the single-thread machine's data memory): outside the registry and `X`, `d` is `σ`'s memory and `d'` is
`σ'`'s on the bytes that were data memory or are new, nothing elsewhere; neither view holds a byte of `X`, which lies
in no new block; the registries they encode are `σ`'s and `σ'`'s, the registry's bytes keep their data-memory status,
and new blocks lie apart from the registry. -/
structure Views (X : BitVec 64 → Prop) (σ σ' : CState) (d d' : DataMem) : Prop where
  live : ∀ q, AllocModel.live d q = σ.live q
  live' : ∀ q, AllocModel.live d' q = σ'.live q
  mem : ∀ p, ¬ InRange base size p → ¬ X p → d.get? p = σ.mem[p]?
  mem' : ∀ p, ¬ InRange base size p → ¬ X p → (σ.mem[p]?).isSome ∨ NewIn σ σ' p → d'.get? p = σ'.mem[p]?
  memN : ∀ p, ¬ InRange base size p → σ.mem[p]? = none → ¬ NewIn σ σ' p → d'.get? p = none
  memX : ∀ p, X p → d.get? p = none ∧ d'.get? p = none
  xnew : ∀ p, X p → ¬ NewIn σ σ' p
  reg : ∀ p, InRange base size p → ((d'.get? p).isSome ↔ (d.get? p).isSome)
  apart : ∀ q n, σ'.live q = some n → σ.live q ≠ some n → Apart q n base size

/-! ## Facts -/

theorem notReg {q x : BitVec 64} {n : Nat} (hA : Apart q n base size) (hnw : NoWrap q n) (hx : InRange q n x) :
    ¬ InRange base size x := by
  have e := eq_add_sub q x
  rw [e]
  exact not_inRange_of_apart hA hnw base_nw hx

/-- **An outcome in which the caller returns**, its parts. -/
structure Ret (stack : Nat) (ext : Int64 → Option AllocFn) (a : Int64) (f : AllocFn) (i : Nat) (σ σ' : CState)
    (t t' : Thread) : Prop where
  ret : Returned (tdata t σ.mem) (tdata t' σ'.mem) t'
  eff : AllocEffect f σ σ' (tdata t σ.mem) (tdata t' σ'.mem)
  frame : ∀ p, ¬ allocFp stack σ.live f (tdata t σ.mem) p → (σ.mem[p]?).isSome → σ'.mem[p]? = σ.mem[p]?
  retKept : ∀ p, InRange (rspOf t.cpu) 8 p → ¬ freedFp σ.live f (tdata t σ.mem) p → σ'.mem[p]? = σ.mem[p]?
  dom : ∀ p, (σ.mem[p]?).isSome → σ'.mem[p]? = none → freedFp σ.live f (tdata t σ.mem) p
  fs : t'.fs = t.fs
  ok : AllocOk f t'.cpu
  guard : AllocGuard i σ σ'

omit [AllocModel] in
theorem ret_of_call {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {f : AllocFn} {i : Nat}
    {σ σ' : CState} {t t' : Thread} (hc : ((allocOracleA stack ext).guard AllocGuard).call a i σ σ')
    (ha : ext a = some f) (ht : σ.threads i = some t) (ht' : σ'.threads i = some t') (hrun : t'.status = .run) :
    Ret stack ext a f i σ σ' t t' := by
  obtain ⟨⟨-, hc | ⟨f1, t1, -, -, ht1, rfl⟩⟩, hg⟩ := hc
  · obtain ⟨⟨⟨f0, t0, t1, hf0, ht0, hth, hret, heff, hfr, hra⟩, hkd, hfs⟩, hok⟩ := hc
    rw [ha] at hf0; cases hf0
    rw [ht] at ht0; cases ht0
    have e : t1 = t' := by rw [hth] at ht'; simpa [setThread] using ht'
    subst e
    exact ⟨hret, heff, hfr, hra, fun p hs hn ↦ (hkd f t ha ht p hs hn).1, (hfs t t1 ht ht').1, hok f t1 ha ht', hg⟩
  · rw [ht] at ht1; cases ht1
    simp only [abortAt, setThread, ↓reduceIte, Option.some.injEq] at ht'
    rw [← ht'] at hrun; cases hrun

section
variable {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {f : AllocFn} {i : Nat} {σ σ' : CState}
  {t t' : Thread} {d d' : DataMem} {X : BitVec 64 → Prop}

/-- A byte that is neither the registry's, nor the stack window's, nor freed or moved, nor new, nor `posix_memalign`'s
word, reads alike in the views. -/
theorem Ret.same (h : Ret stack ext a f i σ σ' t t') (hv : Views X σ σ' d d') {p : BitVec 64}
    (hg : ¬ InRange base size p) (hw : ¬ InRange (rspOf t.cpu - BitVec.ofNat 64 stack) stack p)
    (hfr : ¬ freedFp σ.live f (tdata t σ.mem) p) (hn : ¬ NewIn σ σ' p)
    (hpm : f = .posixMemalign → ¬ InRange (reg t.cpu .rdi) 8 p) : d'.get? p = d.get? p := by
  by_cases hX : X p
  · rw [(hv.memX p hX).1, (hv.memX p hX).2]
  rw [hv.mem p hg hX]
  cases hσ : σ.mem[p]? with
  | none => exact hv.memN p hg hσ hn
  | some v =>
    rw [hv.mem' p hg hX (.inl (by rw [hσ]; rfl)), ← hσ]
    by_cases hfp : allocFp stack σ.live f (tdata t σ.mem) p
    · rcases hfp with hp | hp
      · exact h.retKept p (inRange_split hp hw) hfr
      · cases f with
        | malloc | calloc => exact hp.elim
        | posixMemalign => exact absurd hp (hpm rfl)
        | free | realloc => exact absurd hp hfr
    · exact h.frame p hfp (by rw [hσ]; rfl)

/-- A byte of data memory that is not freed or moved stays so in the view after. -/
theorem Ret.kept (h : Ret stack ext a f i σ σ' t t') (hv : Views X σ σ' d d') {p : BitVec 64}
    (hfr : ¬ freedFp σ.live f (tdata t σ.mem) p) (hp : (d.get? p).isSome) : (d'.get? p).isSome := by
  by_cases hg : InRange base size p
  · exact (hv.reg p hg).mpr hp
  · have hX : ¬ X p := fun hX ↦ by rw [(hv.memX p hX).1] at hp; cases hp
    rw [hv.mem p hg hX] at hp
    rw [hv.mem' p hg hX (.inl hp)]
    cases h2 : σ'.mem[p]? with
    | some _ => rfl
    | none => exact absurd (h.dom p hp h2) hfr

/-- A byte of a new block reads as the machine's in the view after. -/
theorem Views.new (hv : Views X σ σ' d d') {q x : BitVec 64} {n : Nat} (hl : σ'.live q = some n)
    (hne : σ.live q ≠ some n) (hnw : NoWrap q n) (hx : InRange q n x) : d'.get? x = σ'.mem[x]? := by
  exact hv.mem' x (notReg (hv.apart q n hl hne) hnw hx) (fun hX ↦ hv.xnew x hX ⟨q, n, hl, hne, hx⟩)
    (.inr ⟨q, n, hl, hne, hx⟩)

/-- A byte of a fresh block was not data memory in the view before. -/
theorem Views.fresh (hv : Views X σ σ' d d') {q x : BitVec 64} {n : Nat} (hfb : FreshBlock σ σ' q n)
    (hx : InRange q n x) : d.get? x = none := by
  have hne : σ.live q ≠ some n := by rw [hfb.2.2.2.1]; simp
  by_cases hX : X x
  · exact (hv.memX x hX).1
  rw [hv.mem x (notReg (hv.apart q n hfb.2.2.2.2 hne) hfb.1 hx) hX]
  exact (hfb.2.1 x hx).1

/-- A fresh block in the views: `Alloc.Fresh` and `Alloc.Adds`. -/
theorem Views.freshAdds (hv : Views X σ σ' d d') {q : BitVec 64} {n : Nat} (hfb : FreshBlock σ σ' q n)
    (hkeep : ∀ r, r ≠ q → σ'.live r = σ.live r) : Fresh d d' q n ∧ Adds d d' q n := by
  have hne : σ.live q ≠ some n := by rw [hfb.2.2.2.1]; simp
  refine ⟨⟨hfb.1, fun j hj ↦ hv.fresh hfb (inRange_of_lt hj), fun j hj ↦ ?_, hv.apart q n hfb.2.2.2.2 hne⟩,
    ⟨by rw [hv.live']; exact hfb.2.2.2.2, fun r hr ↦ by rw [hv.live', hv.live]; exact hkeep r hr,
      by rw [hv.live]; exact hfb.2.2.2.1⟩⟩
  rw [hv.new hfb.2.2.2.2 hne hfb.1 (inRange_of_lt hj)]
  exact (hfb.2.1 _ (inRange_of_lt hj)).2

theorem saved_of (h : Ret stack ext a f i σ σ' t t') (hv : Views X σ σ' d d')
    (hnf : ∀ p, ¬ freedFp σ.live f (tdata t σ.mem) p) : Saved { t.cpu with dmem := d } { t'.cpu with dmem := d' } :=
  ⟨h.ret.2.2.2.1, fun p hp ↦ h.kept hv (hnf p) hp, h.ret.2.2.2.2⟩

end

/-! ## The frame -/

section
variable {ext : Int64 → Option AllocFn} {a : Int64} {f : AllocFn} {i : Nat} {σ σ' : CState} {t t' : Thread}
  {d d' : DataMem} {X : BitVec 64 → Prop}

/-- **The call's frame in the views** (`Alloc.AFrame`) around `R`, which holds the freed or moved block, the new
blocks and `posix_memalign`'s word. -/
theorem Ret.aframe (h : Ret AllocModel.stack ext a f i σ σ' t t') (hv : Views X σ σ' d d') {R : BitVec 64 → Prop}
    (hfr : ∀ p, ¬ R p → ¬ freedFp σ.live f (tdata t σ.mem) p) (hn : ∀ p, NewIn σ σ' p → R p)
    (hpm : f = .posixMemalign → ∀ p, InRange (reg t.cpu .rdi) 8 p → R p) :
    AFrame { t.cpu with dmem := d } { t'.cpu with dmem := d' } R := fun p hp ↦
  h.same hv (fun hg ↦ hp (.inr (.inl hg))) (fun hw ↦ hp (.inr (.inr hw))) (hfr p fun hr ↦ hp (.inl hr))
    (fun hn' ↦ hp (.inl (hn p hn'))) fun hf hr ↦ hp (.inl (hpm hf p hr))

/-! ## `malloc`, `calloc`, `posix_memalign` -/

omit [AllocModel] in
/-- The new bytes of a call making one block `q` live. -/
theorem newIn_one {q : BitVec 64} {n : Nat} (hl : σ'.live q = some n) (hkeep : ∀ r, r ≠ q → σ'.live r = σ.live r)
    {p : BitVec 64} (hp : NewIn σ σ' p) : InRange q n p := by
  obtain ⟨n', hl', hx⟩ := newIn_of (fun r hr ↦ .inl (hkeep r hr)) hp
  rw [hl] at hl'; cases hl'; exact hx

theorem malloc_post (h : Ret AllocModel.stack ext a .malloc i σ σ' t t') (hv : Views X σ σ' d d') :
    MallocPost { t.cpu with dmem := d } { t'.cpu with dmem := d' } := by
  have hok : reg t'.cpu .rax ≠ 0 := h.ok
  rcases h.eff with ⟨h0, -⟩ | ⟨hfb, hal, hkeep⟩
  · exact absurd h0 hok
  obtain ⟨hF, hA⟩ := hv.freshAdds hfb hkeep
  exact ⟨fun h0 ↦ absurd h0 hok, fun _ ↦ ⟨hF, hal, hA, h.aframe hv (fun _ _ h ↦ h)
    (fun p hp ↦ newIn_one hfb.2.2.2.2 hkeep hp) nofun⟩, saved_of h hv fun _ h ↦ h⟩

theorem calloc_post (h : Ret AllocModel.stack ext a .calloc i σ σ' t t') (hv : Views X σ σ' d d') :
    CallocPost { t.cpu with dmem := d } { t'.cpu with dmem := d' } := by
  have hok : reg t'.cpu .rax ≠ 0 := h.ok
  rcases h.eff with ⟨h0, -⟩ | ⟨hlt, hfb, hz, hal, hkeep⟩
  · exact absurd h0 hok
  obtain ⟨hF, hA⟩ := hv.freshAdds hfb hkeep
  have hne : σ.live (reg (tdata t' σ'.mem) .rax) ≠ some ((reg t.cpu .rdi).toNat * (reg t.cpu .rsi).toNat) := by
    rw [hfb.2.2.2.1]; simp
  refine ⟨fun h0 ↦ absurd h0 hok, fun _ ↦ ⟨hlt, hF, fun j hj ↦ ?_, hal, hA, h.aframe hv (fun _ _ h ↦ h)
    (fun p hp ↦ newIn_one hfb.2.2.2.2 hkeep hp) nofun⟩, saved_of h hv fun _ h ↦ h⟩
  show d'.get? (reg (tdata t' σ'.mem) .rax + BitVec.ofNat 64 j) = some 0
  rw [hv.new hfb.2.2.2.2 hne hfb.1 (inRange_of_lt hj)]
  exact hz _ (inRange_of_lt hj)

theorem posixMemalign_post (h : Ret AllocModel.stack ext a .posixMemalign i σ σ' t t') (hv : Views X σ σ' d d')
    (hpre : PosixMemalignPre { t.cpu with dmem := d }) :
    PmSuccess { t.cpu with dmem := d } { t'.cpu with dmem := d' } := by
  rcases h.eff with ⟨h0, -⟩ | ⟨b, h0, hfb, hal, hkeep, hw⟩
  · exact absurd h.ok h0
  have hrdi : ∀ j < 8, d'.get? (reg t.cpu .rdi + BitVec.ofNat 64 j) =
      σ'.mem[reg t.cpu .rdi + BitVec.ofNat 64 j]? := fun j hj ↦ by
    have hg : ¬ InRange base size (reg t.cpu .rdi + BitVec.ofNat 64 j) :=
      not_inRange_of_apart hpre.pG hpre.pNw base_nw hj
    have hm := hpre.pMap j hj
    change (d.get? _).isSome = true at hm
    have hX : ¬ X (reg t.cpu .rdi + BitVec.ofNat 64 j) := fun hX ↦ by rw [(hv.memX _ hX).1] at hm; cases hm
    rw [hv.mem _ hg hX] at hm
    exact hv.mem' _ hg hX (.inl hm)
  have hword : word d' (reg t.cpu .rdi) = b := word_of_bytesAt fun j hj ↦ by
    rw [hrdi j (by rw [Int.toBytes_length] at hj; exact hj)]; exact hw j hj
  have hb0 : b ≠ 0 := by
    have := (h.guard b _ hfb.2.2.2.2 (by rw [hfb.2.2.2.1]; simp)).1
    intro e; rw [e] at this; simp at this
  obtain ⟨hF, hA⟩ := hv.freshAdds hfb hkeep
  refine ⟨⟨fun _ ↦ ⟨?_, ?_, fun _ _ ↦ ?_, ?_, h.aframe hv (fun _ _ h ↦ h)
    (fun p hp ↦ .inr ?_) (fun _ p hp ↦ .inl hp)⟩, fun h1 ↦ absurd h0 h1, saved_of h hv fun _ h ↦ h⟩, h0⟩
  · show word d' (reg t.cpu .rdi) ≠ 0; rw [hword]; exact hb0
  · show Fresh d d' (word d' (reg t.cpu .rdi)) _; rw [hword]; exact hF
  · show (word d' (reg t.cpu .rdi)).toNat % _ = 0; rw [hword]; exact hal
  · show Adds d d' (word d' (reg t.cpu .rdi)) _; rw [hword]; exact hA
  · show InRange (word d' (reg t.cpu .rdi)) _ p; rw [hword]; exact newIn_one hfb.2.2.2.2 hkeep hp

end

end

end X86.Conc
