module

public import X86.Cfg.EndConcLibcKit

/-!
# The concurrent allocator's outcomes are `Alloc.Libc`'s

`allocOracle_libc`: an outcome of the multithreaded statement's allocator (`allocOracleA` at the binary's labels,
guarded by `AllocGuard`, as `endOracle` has it before its `errno` writes) in which the caller returns satisfies, on
single-thread views of the caller (`Views`, which may leave out a set of bytes), the postcondition of the host's
contract at the function's label under `Alloc.Libc`, wherever its precondition holds: `MallocPost`, `CallocPost`
(zeros), `PosixMemalignPost` (alignment), `ReallocPost` (the old block's bytes copied, in place or moved) and
`FreePost`, with success and the `%fs` base kept. Abort is an outcome of both (`Contract.aborts`). `endOracle` then
writes the caller's `errno` bytes, which are libc's state outside the single-thread machine's data memory
(`X86/Spec/Alloc.lean`): on views without them, `endOracle`'s whole outcome is `Alloc.Libc`'s
(`EndOracleFacts.allocOracle_libc_end`).
-/

namespace X86.Conc

open X86.Alloc X86.AllocModel Std

@[expose] public section

variable [AllocModel]

section
variable {ext : Int64 → Option AllocFn} {a : Int64} {i : Nat} {σ σ' : CState} {t t' : Thread} {d d' : DataMem}
  {X : BitVec 64 → Prop}

/-- A byte outside the registry that is not data memory after the call is none of the view's after. -/
theorem Views.none_of (hv : Views X σ σ' d d') {x : BitVec 64} (hg : ¬ InRange base size x) (h : σ'.mem[x]? = none) :
    d'.get? x = none := by
  by_cases hX : X x
  · exact (hv.memX x hX).2
  by_cases hc : (σ.mem[x]?).isSome ∨ NewIn σ σ' x
  · rw [hv.mem' x hg hX hc, h]
  · exact hv.memN x hg (by simpa using fun h' ↦ hc (.inl h')) fun h' ↦ hc (.inr h')

/-- `realloc`'s old block in the views: data memory, outside the registry. -/
theorem old_block (hv : Views X σ σ' d d') (hpre : ReallocPre { t.cpu with dmem := d }) {x : BitVec 64}
    (hx : InRange (reg t.cpu .rdi) (sizeAt σ.live (reg t.cpu .rdi)) x) :
    ¬ InRange base size x ∧ ¬ X x ∧ (σ.mem[x]?).isSome := by
  rcases hpre.2.2 with h0 | ⟨old, hl, hm, hnw, hap, -⟩
  · change reg t.cpu .rdi = 0 at h0
    have : σ.live (reg t.cpu .rdi) = none := by rw [← hv.live, h0]; exact live_null d
    simp [sizeAt, this, InRange] at hx
  · change AllocModel.live d (reg t.cpu .rdi) = some old at hl
    rw [hv.live] at hl
    rw [sizeAt, hl, Option.getD_some] at hx
    have hg := notReg hap hnw hx
    have := hm (x - reg t.cpu .rdi).toNat hx
    change (d.get? _).isSome = true at this
    rw [← eq_add_sub] at this
    have hX : ¬ X x := fun hX ↦ by rw [(hv.memX x hX).1] at this; cases this
    rw [hv.mem x hg hX] at this
    exact ⟨hg, hX, this⟩

theorem realloc_post (h : Ret AllocModel.stack ext a .realloc i σ σ' t t') (hv : Views X σ σ' d d')
    (hpre : ReallocPre { t.cpu with dmem := d }) :
    ReallocPost { t.cpu with dmem := d } { t'.cpu with dmem := d' } := by
  have hok : t'.cpu.regs.get64 .rax ≠ 0 := h.ok
  have hold := fun x ↦ old_block (t := t) hv hpre (x := x)
  have hpre0 := hpre.2.2
  have hkept := fun q (hq : ¬ InRange (reg t.cpu .rdi) (sizeAt σ.live (reg t.cpu .rdi)) q) (hs : (d.get? q).isSome) ↦
    h.kept hv (p := q) (fun ⟨m, hl, hx⟩ ↦ hq (by
      change σ.live (reg t.cpu .rdi) = some m at hl; rw [sizeAt, hl]; exact hx)) hs
  have hframe := fun (R : BitVec 64 → Prop) hfr hn ↦ h.aframe (d := d) (d' := d') hv (R := R) hfr hn nofun
  have hfrd : ∀ x, freedFp σ.live .realloc (tdata t σ.mem) x →
      InRange (reg t.cpu .rdi) (sizeAt σ.live (reg t.cpu .rdi)) x := by
    rintro x ⟨m, hl, hx⟩
    change σ.live (reg t.cpu .rdi) = some m at hl
    rw [sizeAt, hl]; exact hx
  rcases h.eff with ⟨h0, -⟩ | ⟨hmv, hkeep⟩
  · exact absurd h0 hok
  have hsv := h.ret.2.2.2.1
  have hdf := h.ret.2.2.2.2
  unfold ReallocPost oldOf
  dsimp only [reg, tdata, sizeAt] at hmv hkeep hold hpre0 hkept hframe hfrd hsv hdf ⊢
  simp only [hv.live, hv.live']
  generalize hp : t.cpu.regs.get64 .rdi = p at hmv hkeep hold hpre0 hkept hframe hfrd ⊢
  generalize ha : t'.cpu.regs.get64 .rax = b at hmv hkeep hok hframe ⊢
  generalize hn : (t.cpu.regs.get64 .rsi).toNat = n at hmv ⊢
  generalize hk : (σ.live p).getD 0 = k at hmv hold hkept hframe hfrd ⊢
  obtain ⟨hal, hcp, hold', hcase⟩ := hmv
  have hnew : ∀ x, InRange b n x → ¬ InRange base size x ∧ ¬ X x ∧ d'.get? x = σ'.mem[x]? := by
    intro x hx
    rcases hcase with ⟨rfl, hnw, hlv, hg⟩ | ⟨-, hfb, -⟩
    · by_cases hxk : InRange b k x
      · exact ⟨(hold x hxk).1, (hold x hxk).2.1, hv.mem' x (hold x hxk).1 (hold x hxk).2.1 (.inl (hold x hxk).2.2)⟩
      · have hne : σ.live b ≠ some n := fun e ↦ hxk (by rw [← hk, e]; exact hx)
        exact ⟨notReg (hv.apart b n hlv hne) hnw hx, fun hX ↦ hv.xnew x hX ⟨b, n, hlv, hne, hx⟩,
          hv.new hlv hne hnw hx⟩
    · have hne : σ.live b ≠ some n := by rw [hfb.2.2.2.1]; simp
      exact ⟨notReg (hv.apart b n hfb.2.2.2.2 hne) hfb.1 hx, fun hX ↦ hv.xnew x hX ⟨b, n, hfb.2.2.2.2, hne, hx⟩,
        hv.new hfb.2.2.2.2 hne hfb.1 hx⟩
  have hnw : NoWrap b n := by
    rcases hcase with ⟨rfl, hnw, -⟩ | ⟨-, hfb, -⟩
    · exact hnw
    · exact hfb.1
  have hlb : σ'.live b = some n := by
    rcases hcase with ⟨rfl, -, hlv, -⟩ | ⟨-, hfb, -⟩
    · exact hlv
    · exact hfb.2.2.2.2
  have hap : Apart b n base size := by
    by_cases hne : σ.live b = some n
    · rcases hcase with ⟨rfl, -⟩ | ⟨-, hfb, -⟩
      · rcases hpre0 with h0 | ⟨old, hl, -, -, hap, -⟩
        · exact absurd h0 hok
        · change AllocModel.live d b = some old at hl
          rw [hv.live, hne] at hl; cases hl; exact hap
      · rw [hfb.2.2.2.1] at hne; cases hne
    · exact hv.apart b n hlb hne
  have hkeep' : ∀ r, r ≠ b → σ'.live r = σ.live r ∨ σ'.live r = none := by
    intro r hr
    by_cases hrp : r = p
    · rcases hcase with ⟨rfl, -⟩ | ⟨-, -, hlv⟩
      · exact absurd hrp hr
      · rw [hrp]; exact .inr hlv
    · exact .inl (hkeep r hr hrp)
  refine ⟨fun h0 ↦ absurd h0 hok, fun _ ↦ ⟨hnw, fun j hj ↦ ?_, hap, hal, fun j hj ↦ ?_, fun j hj hx ↦ ?_,
    fun j hj hx ↦ ?_, hlb, fun _ hne ↦ ?_, fun q h1 h2 ↦ hkeep q h2 h1, ?_, ⟨hsv, hkept, hdf⟩, fun hne ↦ ?_⟩⟩
  · rw [(hnew _ (inRange_of_lt hj)).2.2]
    rcases hcase with ⟨rfl, -, -, hg⟩ | ⟨-, hfb, -⟩
    · by_cases hjk : j < k
      · rw [hcp j (Nat.lt_min.mpr ⟨hjk, hj⟩)]; exact (hold _ (inRange_of_lt hjk)).2.2
      · have hx : ¬ InRange b k (b + BitVec.ofNat 64 j) := by
          unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
          have := hnw; unfold NoWrap at this; have := b.isLt
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact (hg _ (inRange_of_lt hj) hx).2
    · exact (hfb.2.1 _ (inRange_of_lt hj)).2
  · have ho := hold _ (inRange_of_lt (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)))
    rw [(hnew _ (inRange_of_lt (Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)))).2.2, hcp j hj, hv.mem _ ho.1 ho.2.1]
  · rw [hv.mem _ (hnew _ (inRange_of_lt hj)).1 (hnew _ (inRange_of_lt hj)).2.1]
    rcases hcase with ⟨rfl, -, -, hg⟩ | ⟨-, hfb, -⟩
    · exact (hg _ (inRange_of_lt hj) hx).1
    · exact (hfb.2.1 _ (inRange_of_lt hj)).1
  · exact hv.none_of (hold _ (inRange_of_lt hj)).1 (hold' _ (inRange_of_lt hj) hx)
  · rcases hcase with ⟨rfl, -⟩ | ⟨-, -, hlv⟩
    · exact absurd rfl hne
    · exact hlv
  · refine hframe _ (fun x hx hf ↦ hx (.inl (hfrd x hf))) fun x hx ↦ .inr ?_
    obtain ⟨n', hl', hx'⟩ := newIn_of hkeep' hx
    rw [hlb] at hl'; cases hl'; exact hx'
  · rcases hcase with ⟨rfl, -⟩ | ⟨-, hfb, -⟩
    · exact absurd rfl hne
    · exact hfb.2.2.2.1

theorem free_post (h : Ret AllocModel.stack ext a .free i σ σ' t t') (hv : Views X σ σ' d d')
    (hpre : FreePre { t.cpu with dmem := d }) :
    FreePost { t.cpu with dmem := d } { t'.cpu with dmem := d' } := by
  have hfn : ∀ x n, σ.live (reg t.cpu .rdi) = some n → InRange (reg t.cpu .rdi) n x →
      freedFp σ.live .free (tdata t σ.mem) x := fun x n hl hx ↦ ⟨n, hl, hx⟩
  have hnN : σ'.live = (fun q ↦ if q = reg t.cpu .rdi then none else σ.live q) ∨ σ'.live = σ.live →
      ∀ x, ¬ NewIn σ σ' x := by
    rintro (e | e) x ⟨q, n, hl, hne, -⟩
    · rw [e] at hl
      by_cases hq : q = reg t.cpu .rdi
      · simp [hq] at hl
      · simp only [hq, ↓reduceIte] at hl; exact hne hl
    · rw [e] at hl; exact hne hl
  refine ⟨fun h0 ↦ ?_, fun n hl h0 ↦ ?_⟩
  · change reg t.cpu .rdi = 0 at h0
    have hl0 : σ.live (reg t.cpu .rdi) = none := by rw [← hv.live, h0]; exact live_null d
    have hsame : σ'.live = σ.live := by
      rcases h.eff with ⟨-, e⟩ | ⟨n, hl, -, -⟩
      · exact e
      · change σ.live (reg t.cpu .rdi) = some n at hl; rw [hl0] at hl; cases hl
    have hnf : ∀ x, ¬ freedFp σ.live .free (tdata t σ.mem) x := by
      rintro x ⟨n, hl, -⟩; change σ.live (reg t.cpu .rdi) = some n at hl; rw [hl0] at hl; cases hl
    exact ⟨fun q ↦ by rw [hv.live', hv.live, hsame], h.aframe hv (fun x _ ↦ hnf x)
      (fun x hx ↦ hnN (.inr hsame) x hx) nofun, ⟨h.ret.2.2.2.1, fun q _ hs ↦ h.kept hv (hnf q) hs, h.ret.2.2.2.2⟩⟩
  · change AllocModel.live d (reg t.cpu .rdi) = some n at hl
    rw [hv.live] at hl
    obtain ⟨n', hl', hun, hdrop⟩ : ∃ n', σ.live (reg t.cpu .rdi) = some n' ∧
        (∀ p, InRange (reg t.cpu .rdi) n' p → σ'.mem[p]? = none) ∧
        σ'.live = fun q ↦ if q = reg t.cpu .rdi then none else σ.live q := by
      rcases h.eff with ⟨e, -⟩ | h'
      · exact absurd e h0
      · exact h'
    rw [hl] at hl'; cases hl'
    have hown : ∃ k, Owned { t.cpu with dmem := d } (reg t.cpu .rdi) k := hpre.2.resolve_left h0
    obtain ⟨k, hk, -, hnw, hap, -⟩ := hown
    change AllocModel.live d (reg t.cpu .rdi) = some k at hk
    rw [hv.live, hl] at hk; cases hk
    refine ⟨fun j hj ↦ hv.none_of (notReg hap hnw (inRange_of_lt hj)) (hun _ (inRange_of_lt hj)),
      by rw [hv.live', hdrop]; simp, fun q hq ↦ ?_, h.aframe hv (fun x hx hf ↦ hx ?_)
        (fun x hx ↦ absurd hx (hnN (.inl hdrop) x)) nofun,
      ⟨h.ret.2.2.2.1, fun q hq hs ↦ h.kept hv (fun hf ↦ hq ?_) hs, h.ret.2.2.2.2⟩⟩
    · rw [hv.live', hv.live, hdrop]; simp [hq]
    · obtain ⟨m, hm, hx⟩ := hf
      change σ.live (reg t.cpu .rdi) = some m at hm
      rw [hl] at hm; cases hm; exact hx
    · obtain ⟨m, hm, hx⟩ := hf
      change σ.live (reg t.cpu .rdi) = some m at hm
      rw [hl] at hm; cases hm; exact hx

end

omit [AllocModel] in
theorem binAllocExt_label [Labels] {a : Int64} {f : AllocFn} (h : binAllocExt a = some f) :
    a = Labels.label (match f with
      | .malloc => "malloc" | .calloc => "calloc" | .posixMemalign => "posix_memalign" | .realloc => "realloc"
      | .free => "free") := by
  unfold binAllocExt at h
  repeat' split at h
  all_goals first | (cases h; assumption) | cases h

/-- **Every allocator outcome in which the caller returns is `Alloc.Libc`'s**: on views of the caller (without any set
`X` of bytes), the host's contract at the label holds the outcome wherever its precondition holds. -/
theorem allocOracle_libc [XHostV] (hlibc : Libc) {X : BitVec 64 → Prop} {a : Int64} {i : Nat} {σ σ' : CState}
    {t t' : Thread}
    (hc : ((allocOracleA AllocModel.stack binAllocExt).guard AllocGuard).call a i σ σ')
    (ht : σ.threads i = some t) (ht' : σ'.threads i = some t') (hrun : t'.status = .run) {d d' : DataMem}
    (hv : Views X σ σ' d d') :
    ∃ c, XHost0.ext a = some c ∧
      (c.pre { t.cpu with dmem := d } → c.post { t.cpu with dmem := d } { t'.cpu with dmem := d' }) := by
  obtain ⟨f, -, hf, -⟩ := hc.1.1
  have h := ret_of_call hc hf ht ht' hrun
  have ha := binAllocExt_label hf
  cases f with
  | malloc =>
    exact ⟨⟨MallocPre, FsKept (Success MallocPost), true⟩, by rw [ha]; exact hlibc.mallocC,
      fun _ ↦ ⟨⟨malloc_post h hv, h.ok⟩, fs_kept h.fs⟩⟩
  | calloc =>
    exact ⟨⟨CallocPre, FsKept (Success CallocPost), true⟩, by rw [ha]; exact hlibc.callocC,
      fun _ ↦ ⟨⟨calloc_post h hv, h.ok⟩, fs_kept h.fs⟩⟩
  | posixMemalign =>
    exact ⟨⟨PosixMemalignPre, FsKept PmSuccess, true⟩, by rw [ha]; exact hlibc.posixMemalignC,
      fun hp ↦ ⟨posixMemalign_post h hv hp, fs_kept h.fs⟩⟩
  | realloc =>
    exact ⟨⟨ReallocPre, FsKept (Success ReallocPost), true⟩, by rw [ha]; exact hlibc.reallocC,
      fun hp ↦ ⟨⟨realloc_post h hv hp, h.ok⟩, fs_kept h.fs⟩⟩
  | free =>
    exact ⟨⟨FreePre, FsKept FreePost, false⟩, by rw [ha]; exact hlibc.freeC, fun hp ↦ ⟨free_post h hv hp, fs_kept h.fs⟩⟩

end

end X86.Conc
