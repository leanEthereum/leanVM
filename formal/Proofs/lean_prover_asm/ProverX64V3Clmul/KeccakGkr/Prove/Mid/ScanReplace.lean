module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanK

/-!
# A runtime call that replaces blocks of the run (x86-64)

`realloc` and `RawVec::grow_one` take blocks of the run `ob` (the old buffer, or none) and leave new
ones `nb` live (the regrown buffer: one of `ob` kept in place, or a block handed out from the
runtime's memory, unmapped memory or `ob`'s bytes). Their `RtPost` gives back `ob` and may write the
call's stack (the `RawVecInner` on the frame, the scratch stack).

- `RunAt.replace`: the run after such a call, its blocks `nb`, then those of `bl` not in `ob`;
- `replace_disj`: those blocks pairwise apart.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open NativeRustcX64.Sym.Cfg (Unm)
open ProverAsm.Statement.TranscriptTier (Region PsHeap)

public section

variable [Kraken.Labels] {c : Call}

/-- The run's blocks after a call that replaces `ob` by `nb`. -/
@[expose] def replBl (bl ob nb : List Region) : List Region := nb ++ bl.filter fun x ↦ x ∉ ob

omit [Kraken.Labels] in
theorem mem_replBl {bl ob nb : List Region} {x : Region} :
    x ∈ replBl bl ob nb ↔ x ∈ nb ∨ (x ∈ bl ∧ x ∉ ob) := by
  simp [replBl]

/-- **A runtime call that replaces the run's blocks `ob` by `nb`**, from RSP `2000` below the
entry's: its `Frame` writes the scratch stack and gives `G`, each byte of `G` on the call's stack
not the runtime's after the call and mapped then, or in `ob`; every live block not in `ob` stays live; each of
`nb` live after the call, and one of `ob` or, byte for byte, the runtime's, unmapped or `ob`'s at the
call; the live blocks after the call are old ones and `nb`. -/
theorem RunAt.replace (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl ob nb : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc σ2 : RtState} {d d' : MachineData}
    (hr : RunAt c lines bl sp σc d) (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hpos : ∀ x ∈ bl, 0 < x.2) (hob : ∀ x ∈ ob, x ∈ bl) {G : BitVec 64 → Prop}
    (hf : Frame c.rt σc σ2 (scratch d c.S) G d d')
    (hG : ∀ p, G p → (scratchRet c.m0 c.n p ∧ ¬σ2.own p ∧ (d'.dmem.get? p).isSome) ∨
      ∃ x ∈ ob, InRange x.1 x.2 p)
    (hlive : ∀ x ∈ σc.live, x ∉ ob → x ∈ σ2.live)
    (hnb : ∀ x ∈ nb, x ∈ σ2.live ∧ (x ∈ ob ∨ ∀ p, InRange x.1 x.2 p →
      σc.own p ∨ (d.dmem.get? p).isNone ∨ ∃ y ∈ ob, InRange y.1 y.2 p))
    (hnew : ∀ x ∈ σ2.live, x ∈ σc.live ∨ x ∈ nb) :
    RunAt c lines (replBl bl ob nb) sp σ2 d' := by
  -- The call's gifts: `ob`'s bytes; its stack bytes in `G` count as writes.
  have hf' : Frame c.rt σc σ2 (fun p ↦ scratch d c.S p ∨ (G p ∧ scratchRet c.m0 c.n p))
      (fun p ↦ ∃ x ∈ ob, InRange x.1 x.2 p) d d' := by
    obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := hf
    refine ⟨fun p hp hm ↦ ?_, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
    · -- A gift on the call's stack is a byte that the call may have changed, and data memory after it.
      by_cases hg : G p
      · rcases hG p hg with ⟨-, -, hm'⟩ | hx
        · exact hm'
        · exact absurd (.inr hx) hp
      · exact hk p (fun h ↦ h.elim (fun h ↦ hp (.inl h)) hg) hm
    · rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (.inl h))
      · rcases hG p h with ⟨hst, -⟩ | hx
        · exact .inr (.inl (.inr ⟨h, hst⟩))
        · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr h))
    · rcases ho p hp with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · rcases hG p h with ⟨-, hno, -⟩ | hx
        · exact absurd hp hno
        · exact .inr (.inr hx)
  -- A byte of `ob`: the runtime's, unmapped or an old line's at the entry; not shared, not the
  -- transcript's.
  have hobB : ∀ p, (∃ x ∈ ob, InRange x.1 x.2 p) →
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p :=
    fun p ⟨x, hx, hin⟩ ↦ ⟨(hr.blocks x (hob x hx)).2 p hin, hr.blOff x (hob x hx) p hin⟩
  have hWs : ∀ p, (scratch d c.S p ∨ (G p ∧ scratchRet c.m0 c.n p)) → scratchRet c.m0 c.n p :=
    fun p hp ↦ hp.elim (he.scratch_call hr1) And.right
  refine hr.call he hf' (fun p hp ↦ .inl (hWs p hp)) (fun p hp ↦ ⟨(hobB p hp).1, (hobB p hp).2.1⟩)
    (fun x hx ↦ ?_) (fun x hx ↦ (hnew x hx).imp_right fun hx p hp ↦ ?_) (fun x hx ↦ ?_) (hr.ps_call he hf' (fun p hp hps ↦ (he.psBytes_off hps).1
      (hWs p hp)) (fun p hp ↦ (hobB p hp).2.2) fun x hx ↦ ?_)
  · by_cases hxo : x ∈ ob
    · exact .inr ⟨(hpos x (hob x hxo)).ne', fun p hp ↦ ⟨⟨x, hxo, hp⟩, (hobB p ⟨x, hxo, hp⟩).1⟩⟩
    · exact .inl (hlive x hx hxo)
  · rcases (hnb x hx).2 with hxo | hby
    · exact (hobB p ⟨x, hxo, hp⟩).2.1
    · rcases hby p hp with h | h | h
      · exact (hr.off_of_born he (.inl h)).1
      · exact (hr.off_of_born he (.inr h)).1
      · exact (hobB p h).2.1
  · rcases mem_replBl.mp hx with hx | ⟨hxb, hxo⟩
    · obtain ⟨hl, hor⟩ := hnb x hx
      refine ⟨hl, fun p hp ↦ ?_⟩
      rcases hor with hxo | hby
      · exact hobB p ⟨x, hxo, hp⟩
      · rcases hby p hp with h | h | h
        · exact ⟨hr.born (.inl h), hr.off_of_born he (.inl h)⟩
        · exact ⟨hr.born (.inr h), hr.off_of_born he (.inr h)⟩
        · exact hobB p h
    · exact ⟨hlive x (hr.blocks x hxb).1 hxo, fun p hp ↦
        ⟨(hr.blocks x hxb).2 p hp, hr.blOff x hxb p hp⟩⟩
  · -- a block of the transcript is none of `ob`: its first byte is the transcript's
    refine hlive x (hr.psLive he x hx) fun hxo ↦ ?_
    have h0 := inRange_first (psBlocks_pos hx)
    exact (hobB x.1 ⟨x, hxo, h0⟩).2.2 (.inr ⟨x, hx, h0⟩)

/-- **The blocks after the replacement are pairwise apart**: `bl`'s were; each new one is one of
`ob`, or its bytes were the runtime's, unmapped or `ob`'s at the call, so none of the blocks kept. -/
theorem replace_disj {lines : Nat → BitVec 64 × Nat} {bl ob nb : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc : RtState} {d : MachineData}
    (hr : RunAt c lines bl sp σc d) (hdj : bl.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2)
    (hpos : ∀ x ∈ bl, 0 < x.2) (hob : ∀ x ∈ ob, x ∈ bl)
    (hnb : ∀ x ∈ nb, 0 < x.2 ∧ (x ∈ ob ∨ ∀ p, InRange x.1 x.2 p →
      σc.own p ∨ (d.dmem.get? p).isNone ∨ ∃ y ∈ ob, InRange y.1 y.2 p))
    (hnbd : nb.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) :
    (replBl bl ob nb).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
  -- Two different blocks of `bl` are apart.
  have hne : ∀ x ∈ bl, ∀ y ∈ bl, x ≠ y → Apart x.1 x.2 y.1 y.2 := by
    clear hob hnb hnbd hpos hr
    induction hdj with
    | nil => intro x hx; cases hx
    | @cons a l hra _ ih =>
      intro x hx y hy hxy
      rcases List.mem_cons.mp hx with hxa | hx' <;> rcases List.mem_cons.mp hy with hya | hy'
      · exact absurd (hxa.trans hya.symm) hxy
      · subst hxa; exact hra _ hy'
      · subst hya; exact apart_symm (hra _ hx')
      · exact ih x hx' y hy' hxy
  refine List.pairwise_append.mpr ⟨hnbd, hdj.filter _, fun a ha b hb ↦ ?_⟩
  obtain ⟨hbl, hbo⟩ : b ∈ bl ∧ b ∉ ob := by simpa using hb
  obtain ⟨hapos, hor⟩ := hnb a ha
  rcases hor with hao | hby
  · exact hne a (hob a hao) b hbl fun h ↦ hbo (h ▸ hao)
  refine apart_of_bytes hapos (hpos b hbl) fun i hi hin ↦ ?_
  obtain ⟨hno, hmap⟩ := hr.block_off hbl (inRange_of_lt b.1 hi)
  rcases hby _ hin with h | h | ⟨y, hy, hiy⟩
  · exact hno h
  · exact not_isNone_of_isSome hmap h
  · have hyb : y ≠ b := fun h ↦ hbo (h ▸ hy)
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (apart_symm (hne y (hob y hy) b hbl hyb))
      (hr.blockNw hbl) (hr.blockNw (hob y hy)) hiy (inRange_of_lt b.1 hi)

end

end ProverX64V3Clmul.KeccakGkr.Prove
