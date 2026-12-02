/-
  Rv64mcFaithful.ProofF.BytecodeNew.Front.Iv

  **The IV and the outer vector** of `Bytecode::new` (labels 255 to 316): the preimage `TAG ‖ words` collected into
  a fresh `9 + 8 len`-byte buffer (`__rust_alloc(9 + 8 len, 1)`, exact: the model's `galloc`; `memcpy` of `TAG`
  from the static data, `memcpy` of the words), hashed (`keccak_hash` into the frame at `sp + 0x60`), freed
  (`deallocate`, `used -=`), `nb` computed, the outer vector allocated (`__rust_alloc(24 nb, 8)`), the outer loop's
  registers and slots: from `VOk` to `OutHd 0`. The trace is `newHeadT`'s exactly; the run stops (`a0 = 2`) only
  inside `__rust_alloc`, where `newHeadT` is `none`.

  ## Main definitions

  * `regs4`, `IvMid1`, `IvMid2`

  ## Main results

  * `ra_post`, `ra_post2`, `input_facts`, `galloc_none`, `galloc_some`, `newHeadT_eq`, `tag_eq`, `preimage_eq`,
    `nb_formula`, `iv_pre`, `iv_free`, `iv_outer`, `iv_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Front.Outer
import Rv64mc.Proof.Merkle.HashLeafP

namespace Rv64mc.ProofF.BytecodeNew.Front

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.ProofF.BytecodeNew Rv64mc.Model Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **`__rust_alloc`'s post, exact**: `galloc`'s block and allocator. -/
theorem ra_post {env : EnvH} {h : LHeap} {regs r' : Reg → Word} {m m' : MachineState} {s a : Nat}
    (hs : (regs .x10).toNat = s) (ha : (regs .x11).toNat = a) (hp : RustAllocPost env h regs m r' m') :
    ∃ q h', galloc h s a = some (q, h') ∧ (r' .x10).toNat = q ∧ AllocMem env.alloc m' h' := by
  unfold RustAllocPost at hp
  rw [hs, ha] at hp
  rcases hg : galloc h s a with _ | ⟨q, h'⟩
  · rw [hg] at hp; exact hp.elim
  · rw [hg] at hp; exact ⟨q, h', rfl, hp⟩

/-- **`__rust_alloc`'s post, exact**, as the executor leaves it (reduced). -/
theorem ra_post2 {env : EnvH} {h : LHeap} {r' : Reg → Word} {m' : MachineState} {x y : Word} {s a : Nat}
    (hs : x.toNat = s) (ha : y.toNat = a)
    (hp : match galloc h x.toNat y.toNat with
      | some (p, h') => (r' .x10).toNat = p ∧ AllocMem env.alloc m' h'
      | none => False) :
    ∃ q h', galloc h s a = some (q, h') ∧ (r' .x10).toNat = q ∧ AllocMem env.alloc m' h' := by
  rw [hs, ha] at hp
  rcases hg : galloc h s a with _ | ⟨q, h'⟩
  · rw [hg] at hp; exact hp.elim
  · rw [hg] at hp; exact ⟨q, h', rfl, hp⟩

/-- **The words lie in one window, below the stack limit or above the frame.** -/
theorem input_facts {env : EnvH} {sp : Word} {E : List Hole} {M : MachineState} {base : Word} {ws : List Word}
    (hIn : InputAt env sp E M base ws) (hn : 1 ≤ ws.length) (hsl : env.stackLimit.toNat ≤ sp.toNat) :
    inWindow base (8 * ws.length) = true ∧
      (base.toNat + 8 * ws.length ≤ env.stackLimit.toNat ∨ sp.toNat + 0xc8 ≤ base.toNat) := by
  have hal := hIn.al
  have hfit := hIn.fit
  have e : ∀ k, k < ws.length → (base + BitVec.ofNat 64 (8 * k)).toNat = base.toNat + 8 * k := fun k hk =>
    toNat_off (by omega)
  have w0 := inWindow_iff.1 (hIn.win 0 (by omega))
  have wl := inWindow_iff.1 (hIn.win (ws.length - 1) (by omega))
  rw [e 0 (by omega)] at w0
  rw [e _ (by omega)] at wl
  refine ⟨inWindow_iff.2 ?_, ?_⟩
  · rcases w0 with w0 | w0 <;> rcases wl with wl | wl
    · left; omega
    · exfalso
      have hk : (0x78000000 - base.toNat) / 8 < ws.length := by omega
      have := inWindow_iff.1 (hIn.win _ hk)
      rw [e _ hk] at this; omega
    · omega
    · right; omega
  · by_contra hc
    have hx : base.toNat ≤ max base.toNat env.stackLimit.toNat := le_max_left _ _
    have hp := hIn.prot (BitVec.ofNat 64 (max base.toNat env.stackLimit.toNat))
      (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
    exact hp (.inl ⟨by rw [toNat_ofNat_lt (by omega)]; omega, by rw [toNat_ofNat_lt (by omega)]; omega⟩)

theorem align9 {n : Nat} (hn : 1 ≤ n) : alignSize (9 + 8 * n) = 16 + 8 * n := by
  unfold alignSize alignUp minSize; rw [Nat.max_eq_left (by omega)]; omega

theorem galloc_none {h : LHeap} {s a : Nat} (hn : galloc h s a = none) : h.list.allocate s a = none := by
  unfold galloc LHeap.alloc at hn; simpa using hn

theorem galloc_some {h h' : LHeap} {s a p : Nat} (hs : galloc h s a = some (p, h')) :
    ∃ t, h.list.allocate s a = some (p, t, h'.list) ∧ h'.used = h.used + t := by
  unfold galloc LHeap.alloc at hs
  obtain ⟨⟨p', t, l'⟩, hl, he⟩ := Option.map_eq_some_iff.1 hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨t, hl, rfl⟩

/-- **`newHeadT` after the preimage**: its allocation and free done, the outer vector's allocation. -/
theorem newHeadT_eq {ws : List Word} {l l₁ l₂ : HoleList} {q t : Nat}
    (h1 : l.allocate (9 + 8 * ws.length) 1 = some (q, t, l₁)) (h2 : l₁.deallocate q t = some l₂) :
    newHeadT ws l = (l₂.allocate (24 * (chunksW 16384 ws).length) 8).map
      fun r => (r.2.2, ⟨r.1, r.2.1⟩, max l₁.hi r.2.2.hi) := by
  unfold newHeadT
  simp only [h1, h2, Option.bind_eq_bind, Option.bind_some]
  cases l₂.allocate (24 * (chunksW 16384 ws).length) 8 <;> rfl

/-- A register file naming only a call's four arguments. -/
def regs4 (a0 a1 a2 a3 : Word) : Reg → Word
  | .x10 => a0
  | .x11 => a1
  | .x12 => a2
  | .x13 => a3
  | _ => 0

/-- `TAG`'s nine bytes. -/
theorem tag_eq : tagRust = [0x6c#8, 0x65#8, 0x61#8, 0x6e#8, 0x76#8, 0x6d#8, 0x2d#8, 0x76#8, 0x31#8] := by
  decide +kernel

/-- **The preimage** from its two parts' bytes. -/
theorem preimage_eq {m : MachineState} {q : Word} {ws : List Word}
    (ht : ∀ k (hk : k < 9), m.getByte (q + BitVec.ofNat 64 k) = tagRust[k]'(by rw [tag_eq]; simpa using hk))
    (hw : ∀ k (hk : k < 8 * ws.length), m.getByte (q + BitVec.ofNat 64 (9 + k)) =
      (ws.flatMap toLeBytes)[k]'(by rw [Rv64mc.Proof.Merkle.HashLeafP.length_flat]; exact hk)) :
    (List.range (9 + 8 * ws.length)).map (fun k => m.getByte (q + BitVec.ofNat 64 k)) =
      tagRust ++ ws.flatMap toLeBytes := by
  have htl : tagRust.length = 9 := by rw [tag_eq]; rfl
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_append, htl,
      Rv64mc.Proof.Merkle.HashLeafP.length_flat]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    by_cases hk : k < 9
    · rw [List.getElem_append_left (by omega)]; exact ht k hk
    · rw [List.getElem_append_right (by omega)]
      have := hw (k - 9) (by simp at h1; omega)
      rw [show 9 + (k - 9) = k by omega] at this
      simp only [htl]
      exact this

/-- **`nb`** as the code computes it, on a length of `16 n` words: `(len >> 14) + (len & 0x3ff0 != 0)`. -/
theorem nb_formula {len : Nat} (h16 : len % 16 = 0) (hl : len < 2 ^ 64) :
    BitVec.ofNat 64 len >>> 14 + BinOp.ult.eval 0#64 (BitVec.ofNat 64 len &&& 16368#64) =
      BitVec.ofNat 64 ((len + 16383) / 16384) := by
  have ha : (BitVec.ofNat 64 len &&& 16368#64).toNat = len % 16384 := by
    rw [BitVec.toNat_and, toNat_ofNat_lt hl, show (16368#64 : Word).toNat = 16368 from rfl]
    have e : len = 16 * (len / 16) := by omega
    rw [e, show (16368 : Nat) = 16 * 1023 by norm_num]
    rw [show 16 * (len / 16) = (len / 16) * 2 ^ 4 by ring, show 16 * 1023 = 1023 * 2 ^ 4 by norm_num,
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq,
      show (1023 : Nat) = 2 ^ 10 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.eval, BitVec.toNat_add, BitVec.toNat_ushiftRight, toNat_ofNat_lt hl, Nat.shiftRight_eq_div_pow]
  by_cases h0 : len % 16384 = 0
  · have : BitVec.ult 0#64 (BitVec.ofNat 64 len &&& 16368#64) = false := by
      simp [BitVec.ult, ha, h0]
    simp only [this]
    rw [toNat_ofNat_lt (by omega)]
    simp; omega
  · have : BitVec.ult 0#64 (BitVec.ofNat 64 len &&& 16368#64) = true := by
      simp [BitVec.ult, ha]; omega
    simp only [this]
    rw [toNat_ofNat_lt (by omega)]
    simp; omega

/-- **At the preimage's free** (label 287): the preimage's block at `q` allocated (`h₁` from `h₀`), the IV at
`sp + 96`, the slots at `sp + 16` and `sp + 40`, the frames since `M`, `deallocate`'s arguments. -/
def IvMid1 (env : EnvH) (L : Link) (sp res base : Word) (ws : List Word) (E : List Hole) (h₀ : LHeap)
    (M : MachineState) (q : Nat) (h₁ : LHeap) (R : Reg → Word) (M' : MachineState) : Prop :=
  (R .x1 = L.s4.hi ∧ R .x2 = sp ∧ R .x8 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 ∧
    R .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧ R .x10 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 ∧
    R .x11 = BitVec.ofNat 64 q ∧ R .x12 = 1#64 ∧ R .x13 = BitVec.ofNat 64 (8 * ws.length) + 9#64 ∧
    R .x18 = BitVec.ofNat 64 (8 * ws.length) + 9#64 ∧ R .x21 = base) ∧
  (q % 8 = 0 ∧ env.alloc.bottom ≤ q ∧ q + (16 + 8 * ws.length) ≤ env.alloc.top) ∧
  h₀.list.allocate (9 + 8 * ws.length) 1 = some (q, 16 + 8 * ws.length, h₁.list) ∧
  AllocAt env.alloc M' h₁ (⟨q, 16 + 8 * ws.length⟩ :: E) ∧ FrameW (WrN env sp E) M M' ∧
  M'.getMem (sp + 16#64) = res ∧ M'.getMem (sp + 40#64) = BitVec.ofNat 64 ws.length ∧
  DigestAt M' (sp + 96#64) (fiatShamirIvRust ws) ∧ env.Static M' ∧ M'.code = M.code

/-- **At the outer vector's allocation** (label 306): the preimage freed (`newHeadT` down to the outer vector's
allocation from `l₂`), the IV and the slots kept, `__rust_alloc(24 nb, 8)`'s arguments. -/
def IvMid2 (env : EnvH) (L : Link) (sp res base : Word) (ws : List Word) (E : List Hole) (h₀ : LHeap)
    (M : MachineState) (l₁ l₂ : HoleList) (u : Nat) (R : Reg → Word) (M' : MachineState) : Prop :=
  (R .x1 = L.s5.hi ∧ R .x2 = sp ∧ R .x8 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 ∧
    R .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧ R .x10 = BitVec.ofNat 64 (24 * ((ws.length + 16383) / 16384)) ∧
    R .x11 = 8#64 ∧ R .x18 = BitVec.ofNat 64 ((ws.length + 16383) / 16384) ∧ R .x21 = base) ∧
  newHeadT ws h₀.list = (l₂.allocate (24 * (chunksW 16384 ws).length) 8).map
    (fun r => (r.2.2, ⟨r.1, r.2.1⟩, max l₁.hi r.2.2.hi)) ∧
  AllocAt env.alloc M' ⟨l₂, u⟩ E ∧ FrameW (WrN env sp E) M M' ∧ M'.getMem (sp + 16#64) = res ∧
  M'.getMem (sp + 40#64) = BitVec.ofNat 64 ws.length ∧ DigestAt M' (sp + 96#64) (fiatShamirIvRust ws) ∧
  env.Static M' ∧ M'.code = M.code

-- measured 306k (`#count_heartbeats`, `Elab.async false`): one executor run, four calls, the preimage's bytes
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **The IV** (labels 255 to 286): `__rust_alloc(9 + 8 len, 1)`, `TAG` (from the static data, below the stack and
above the heap) and the words copied, `keccak_hash` into the frame: to `IvMid1`, or a stop only where `newHeadT` is
`none`. -/
theorem iv_pre {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (htag0 : (L.d_c9_3a1b317b.addr, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (L.d_c9_3a1b317b.addr + 8#64, 0x31#64) ∈ env.data)
    (htagR : env.alloc.top ≤ L.d_c9_3a1b317b.addr.toNat ∧ L.d_c9_3a1b317b.addr.toNat + 16 ≤ env.stackLimit.toNat)
    {needA needC needK needD : Nat} (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hcpy : MemcpyGH env p L.memcpy.idx needC) (hkec : KeccakH env p L.keccakHash.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {sp res base : Word} {ws : List Word} {E : List Hole} {h₀ : LHeap} {M0 : MachineState} {R : Reg → Word}
    {M : MachineState} (hok : VOk env sp res base ws M0 R M) (hA : AllocAt env.alloc M h₀ E)
    (hIn : InputAt env sp E M base ws) (hw : WindowsH env sp M)
    (hsl : env.stackLimit.toNat + max needA (max needC (max needK needD)) ≤ sp.toNat)
    (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hal : sp.toNat % 16 = 0)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → newHeadT ws h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ q h₁ R' M', IvMid1 env L sp res base ws E h₀ M q h₁ R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 510, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hv, x2, x10, x9, x11, x12, s28, hV⟩ := hok
  obtain ⟨hlk, hk30⟩ := valid_length hv
  have hk30' := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk30
  have hpos : 1 ≤ 2 ^ Nat.log2 (ws.length / 16) := Nat.one_le_two_pow
  have hfit := hIn.fit
  have hR : R .x2 = sp ∧ R .x10 = res ∧ R .x9 = BitVec.ofNat 64 (8 * ws.length) ∧ R .x11 = base ∧
    R .x12 = BitVec.ofNat 64 ws.length := ⟨x2, x10, x9, x11, x12⟩
  have hH := hra hae h₀ E
  have e16 : (sp + 16#64).toNat = sp.toNat + 16 := toNat_off (by omega)
  have hwf := hw.winFacts
  unfold WinFacts at hwf
  have hA1 : AllocAt env.alloc (M.setMem (sp + 16#64) res) h₀ E :=
    allocAt_keep hA ((FrameW.refl _ _).setMem (a := sp + 16#64) rfl) fun a ha => by
      subst ha; exact ⟨by omega, by omega⟩
  obtain ⟨⟨hb1, ht1, hc1, hu1⟩, hm1, hm2, hm3, hm4, hm5, hm6⟩ := hA1
  have hSt := hV.2.1
  have e9 : (BitVec.ofNat 64 (8 * ws.length) + 9#64).toNat = 9 + 8 * ws.length := by
    rw [toNat_off (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]; omega
  -- the copies' and the hash's arguments
  have etag := hL.d_c9_3a1b317b
  have ht0 := hw.data_ok _ htag0
  have ht1 := hw.data_ok _ htag1
  simp only at ht0 ht1
  rw [inWindow_iff] at ht0 ht1
  have et8 : (L.d_c9_3a1b317b.addr + 8#64).toNat = L.d_c9_3a1b317b.addr.toNat + 8 := toNat_off (by omega)
  rw [et8] at ht1
  obtain ⟨hwin, hord⟩ := input_facts hIn (by omega) (by omega)
  have t9 : (9#64 : Word).toNat = 9 := rfl
  have hb8 := hIn.al
  have e96 : (sp + 96#64).toNat = sp.toNat + 96 := toNat_off (by omega)
  have ofn : ∀ x : Word, BitVec.ofNat 64 x.toNat = x := fun x => by simp
  have t8l : (BitVec.ofNat 64 (8 * ws.length)).toNat = 8 * ws.length := toNat_ofNat_lt (by omega)
  rv_introT hR
  rv_symTH hp stop [574] with [hL] using [hH, hcpy, hkec]
  all_goals try exact ⟨8, rfl⟩
  all_goals try (rw [e9]; simp only [show (1#64 : Word).toNat = 1 from rfl]; omega)
  -- the stop: the preimage's allocation fails
  · intro fr st r' m' ⟨h2', hn⟩ ha
    simp [updReg_apply, Tactic.rf, e9] at hn
    exact hstop fr st r' m' h2' (by unfold newHeadT; rw [galloc_none hn]; rfl) ha
  -- the preimage's block
  all_goals obtain ⟨q, h₁, hga, hq, hmem⟩ := ra_post2 e9 rfl hret1_16
  all_goals have hg := ghost_alloc_fresh (own := []) hA.1 (le_refl _) ⟨8, rfl⟩ hga
  all_goals have hbq := hg.1.2.2.1.block _ (List.mem_cons_self ..)
  all_goals rw [hg.1.1, hg.1.2.1, align9 (by omega)] at hbq
  all_goals simp only [Hole.stop] at hbq
  all_goals have hq' : r1 .x10 = BitVec.ofNat 64 q := BitVec.eq_of_toNat_eq (by rw [hq, toNat_ofNat_lt (by omega)])
  all_goals simp only [hq'] at *
  all_goals simp only [etag, t9, t8l, e9] at *
  all_goals have eq : (BitVec.ofNat 64 q).toNat = q := toNat_ofNat_lt (by omega)
  all_goals have eq9 : (BitVec.ofNat 64 q + 9#64).toNat = q + 9 := by rw [toNat_off (by rw [eq]; omega), eq]
  all_goals have hq8 : q % 8 = 0 := Nat.mod_eq_zero_of_dvd hbq.2.1
  all_goals have hfreshE : ∀ b ∈ E, Disj ⟨q, 16 + 8 * ws.length⟩ b := by
                have := (List.pairwise_cons.1 (List.pairwise_append.1 hg.1.2.2.1.disj).2.1).1
                rw [align9 (by omega)] at this; exact this
  all_goals simp only [eq, eq9] at *
  -- `TAG`'s copy
  · refine Or.inr ⟨?_, Or.inl (by omega)⟩
    rw [show L.d_c9_3a1b317b.addr.toNat / 8 * 8 = L.d_c9_3a1b317b.addr.toNat by omega, ofn,
      show (L.d_c9_3a1b317b.addr.toNat + 9 + 7) / 8 * 8 - L.d_c9_3a1b317b.addr.toNat = 16 by omega]
    exact inWindow_iff.2 (by omega)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · omega
  -- the words' copy
  · refine Or.inr ⟨?_, by omega⟩
    rw [show base.toNat / 8 * 8 = base.toNat by omega, ofn,
      show (base.toNat + 8 * ws.length + 7) / 8 * 8 - base.toNat = 8 * ws.length by omega]
    exact hwin
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · by_contra hc
    have hx := hIn.prot (BitVec.ofNat 64 (max (q + 9) base.toNat)) (by rw [toNat_ofNat_lt (by omega)]; omega)
      (by rw [toNat_ofNat_lt (by omega)]; omega)
    refine hx (.inr (.inr ⟨by rw [toNat_ofNat_lt (by omega)]; omega, by rw [toNat_ofNat_lt (by omega)]; omega,
      fun b hb' hm => (hfreshE b hb').not_mem ?_ hm⟩))
    simp only [Hole.Mem, Hole.stop]; rw [toNat_ofNat_lt (by omega)]; omega
  -- the hash
  · refine Or.inr ⟨?_, Or.inl (by omega)⟩
    rw [show q / 8 * 8 = q by omega]
    exact hw.heap (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  · omega
  -- the memory at the preimage's free
  have hqt : q < 2 ^ 64 := by omega
  have eqn : (BitVec.ofNat 64 q).toNat = q := toNat_ofNat_lt hqt
  have e40 : (sp + 40#64).toNat = sp.toNat + 40 := toNat_off (by omega)
  have hW24 : ∀ a : Word, ((env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      (q ≤ a.toNat ∧ a.toNat < q + (16 + 8 * ws.length)) ∨
      (sp.toNat + 96 ≤ a.toNat ∧ a.toNat < sp.toNat + 128)) →
      WrN env sp E a := by
    rintro a (h | h | h)
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inr ⟨by omega, by omega, fun b hb' hm => (hfreshE b hb').not_mem ⟨h.1, h.2⟩ hm⟩)
    · exact .inl ⟨by omega, by omega⟩
  have hF1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ E, ¬ b.Mem a.toNat))
      (M.setMem (sp + 16#64) res) m1 := fun a ha => hret1_14 a fun h => ha (by
    rcases h with h | h | h | ⟨h1, h2', h3⟩
    · exact .inl ⟨h.1, by simp [updReg_apply, Tactic.rf] at h; omega⟩
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h1, h2', fun b hb' hm => h3 ⟨b, hb', by simp, hm⟩⟩))
  have hF24 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      (q ≤ a.toNat ∧ a.toNat < q + (16 + 8 * ws.length)) ∨
      (sp.toNat + 96 ≤ a.toNat ∧ a.toNat < sp.toNat + 128))
      m1 m4 := by
    refine FrameW.trans (FrameW.trans (fun a ha => hret2_14 a fun h => ha ?_) (fun a ha => hret3_14 a fun h => ha ?_)
      fun _ h => h) (fun a ha => hret4_14 a fun h => ha ?_) fun _ h => h
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inr ⟨by omega, by omega⟩)
  have hF : FrameW (WrN env sp E) M m4 :=
    (((FrameW.refl _ _).setMem (a := sp + 16#64) (v := res) (.inl ⟨by omega, by omega⟩)).trans hF1
      fun a h => by
        rcases h with h | h | h
        · exact .inl ⟨h.1, by omega⟩
        · exact .inr (.inl h)
        · exact .inr (.inr h)).trans
      hF24 hW24
  have hA1 : AllocAt env.alloc m1 h₁ (⟨q, 16 + 8 * ws.length⟩ :: E) := by
    have := (⟨hg.1, hmem⟩ : AllocAt env.alloc m1 h₁ _); rwa [align9 (by omega)] at this
  have hA4 : AllocAt env.alloc m4 h₁ (⟨q, 16 + 8 * ws.length⟩ :: E) :=
    allocAt_keep' hA1 hF24 fun a ha => ⟨by rcases ha with h | h | h <;> omega, fun g hgm hgx => by
      have hc := hA1.1.2.2.1
      have := hc.hole g hgm
      rcases ha with h | h | h
      · simp only [Hole.Mem, Hole.stop] at hgx this; rw [hA1.1.2.1] at this; omega
      · exact (hc.hole_live hgm (List.mem_cons_self ..)).not_mem hgx ⟨h.1, h.2⟩
      · simp only [Hole.Mem, Hole.stop] at hgx this; rw [hA1.1.2.1] at this; omega⟩
  have hS16 : m4.getMem (sp + 16#64) = res := by
    rw [hF24 _ fun h => by rcases h with h | h | h <;> omega, hF1 _ fun h => by rcases h with h | h | h <;> omega,
      MachineState.getMem_setMem_eq]
  have hS40 : m4.getMem (sp + 40#64) = BitVec.ofNat 64 ws.length := by
    rw [hF24 _ fun h => by rcases h with h | h | h <;> omega, hF1 _ fun h => by rcases h with h | h | h <;> omega,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact s28
  -- the IV
  have hF12 : FrameW (WrN env sp E) M m2 :=
    (((FrameW.refl _ _).setMem (a := sp + 16#64) (v := res) (.inl ⟨by omega, by omega⟩)).trans hF1
      fun a h => by
        rcases h with h | h | h
        · exact .inl ⟨h.1, by omega⟩
        · exact .inr (.inl h)
        · exact .inr (.inr h)).trans
      (fun a ha => hret2_14 a fun h => ha (by
        rcases h with h | h
        · exact .inl ⟨h.1, by omega⟩
        · exact .inr (.inr ⟨by omega, by omega, fun b hb' hm => (hfreshE b hb').not_mem
            (show q ≤ a.toNat ∧ a.toNat < q + (16 + 8 * ws.length) by omega) hm⟩))) fun _ h => h
  have htw0 : m1.getMem L.d_c9_3a1b317b.addr = 0x762d6d766e61656c#64 := env.static_data m1 hret1_15 _ htag0
  have htw1 : m1.getMem (L.d_c9_3a1b317b.addr + 8#64) = 0x31#64 := env.static_data m1 hret1_15 _ htag1
  have htb : ∀ k (hk : k < 9), m1.getByte (L.d_c9_3a1b317b.addr + BitVec.ofNat 64 k) =
      tagRust[k]'(by rw [tag_eq]; simpa using hk) := by
    intro k hk
    rcases Nat.lt_or_ge k 8 with h8 | h8
    · rw [getByte_aligned ht0.2 h8, htw0]
      simp only [tag_eq]
      interval_cases k <;> rfl
    · obtain rfl : k = 8 := by omega
      rw [show L.d_c9_3a1b317b.addr + BitVec.ofNat 64 8 = L.d_c9_3a1b317b.addr + 8#64 + BitVec.ofNat 64 0 by
        rw [BitVec.add_assoc]; rfl, getByte_aligned (by rw [et8]; omega) (by decide), htw1]
      simp only [tag_eq]; rfl
  have hpre : (List.range (9 + 8 * ws.length)).map (fun k => m3.getByte (BitVec.ofNat 64 q + BitVec.ofNat 64 k)) =
      tagRust ++ ws.flatMap toLeBytes := by
    refine preimage_eq (fun k hk => ?_) fun k hk => ?_
    · have ea : (BitVec.ofNat 64 q + BitVec.ofNat 64 k).toNat = q + k := by rw [toNat_off (by omega), eqn]
      rw [hret3_17 _ (by rw [ea]; omega) (by rw [ea]; omega), hret2_16 k hk]
      exact htb k hk
    · rw [show BitVec.ofNat 64 q + BitVec.ofNat 64 (9 + k) = BitVec.ofNat 64 q + 9#64 + BitVec.ofNat 64 k from by
        rw [BitVec.add_assoc, ← Rv64mc.Proof.Bytecode.StartsB.add_ofNat 9 k], hret3_16 k hk]
      have hk' : k < 8 * ws.length := hk
      rw [← Rv64mc.Proof.Merkle.HashLeafP.bytes_of_words (m := M) ⟨by omega, fun k hk => hIn.val k hk⟩ hb8 hk']
      simp only [MachineState.getByte]
      have ek : (base + BitVec.ofNat 64 k).toNat = base.toNat + k := toNat_off (by omega)
      rw [hF12 _ fun hw' => hIn.prot _ (by rw [toNat_alignToDword, ek]; omega)
        (by rw [toNat_alignToDword, ek]; omega) hw']
  have hIV : DigestAt m4 (sp + 96#64) (fiatShamirIvRust ws) := by
    rw [fiatShamirIvRust, ← hpre]; exact hret4_16
  obtain ⟨t₁, hal1, -⟩ := galloc_some hga
  have ht1 : t₁ = 16 + 8 * ws.length := by
    rw [← align9 (n := ws.length) (by omega)]; exact (hA.1.2.2.1.alloc_spec ⟨8, rfl⟩ hal1).1
  subst ht1
  refine hk q h₁ _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨hq8, by omega, by omega⟩, hal1, hA4,
    hF, hS16, hS40, hIV, ?_, ?_⟩
  · rv_staticTH
  · rw [hret4_17, hret3_18, hret2_18, hret1_17, MachineState.code_setMem]

-- measured 177k (`#count_heartbeats`, `Elab.async false`): one executor run, one call, the free's frames
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- **The preimage freed** (labels 287 to 305): `deallocate` (`used -=`), `nb`, the outer vector's size: from
`IvMid1` to `IvMid2`. -/
theorem iv_free {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needA needC needK needD : Nat} (hdea : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp res base : Word} {ws : List Word}
    {E : List Hole} {h₀ h₁ : LHeap} {q : Nat} {M : MachineState} {R : Reg → Word} {M' : MachineState}
    (hv : validEncodingRust ws = true) (hm : IvMid1 env L sp res base ws E h₀ M q h₁ R M')
    (hw : WindowsH env sp M) (hsl : env.stackLimit.toNat + max needA (max needC (max needK needD)) ≤ sp.toNat)
    (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hal : sp.toNat % 16 = 0)
    (hk : ∀ l₁ l₂ u R' M'', IvMid2 env L sp res base ws E h₀ M l₁ l₂ u R' M'' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 612, ret, top⟩ :: rest, R', M''⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M'⟩ := by
  obtain ⟨hR, ⟨hq8, hqb, hqe⟩, hal1, hA4, hF, hS16, hS40, hIV, hSt, hcd⟩ := hm
  have hw' := hw.after hcd
  clear hw
  obtain ⟨hlk, hk30⟩ := valid_length hv
  have hk30' := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk30
  have hpos : 1 ≤ 2 ^ Nat.log2 (ws.length / 16) := Nat.one_le_two_pow
  have hwf := hw'.winFacts
  unfold WinFacts at hwf
  have e16 : (sp + 16#64).toNat = sp.toNat + 16 := toNat_off (by omega)
  have e40 : (sp + 40#64).toNat = sp.toNat + 40 := toNat_off (by omega)
  have e96 : (sp + 96#64).toNat = sp.toNat + 96 := toNat_off (by omega)
  have hqt : q < 2 ^ 64 := by omega
  have eqn : (BitVec.ofNat 64 q).toNat = q := toNat_ofNat_lt hqt
  rv_introT hR
  have hDl := hdea h₁.list
  have hA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
    rw [hL.d_ALLOCATOR, hD, (imgFacts hae).1]; rfl
  have hAa : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR, hD, (imgFacts hae).1]; rfl
  have e9' : (BitVec.ofNat 64 (8 * ws.length) + 9#64).toNat = 9 + 8 * ws.length := by
    rw [toNat_off (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]; omega
  have hpc := Rv64mc.ProofF.Alloc.Deallocate.deallocPreC_of_allocAt hae hA4 (List.mem_cons_self ..)
    (regs := regs4 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) (BitVec.ofNat 64 q) 1#64
      (BitVec.ofNat 64 (8 * ws.length) + 9#64)) hA8 eqn (by simp only [regs4]; rw [e9', align9 (by omega)])
      ⟨8, rfl⟩
  have h16 : ws.length % 16 = 0 := by omega
  have hnbF := nb_formula h16 (show ws.length < 2 ^ 64 by omega)
  have hnb := nb_eq ws
  have hnb1 : 1 ≤ (ws.length + 16383) / 16384 := by omega
  have hnbl : (ws.length + 16383) / 16384 ≤ 2 ^ 20 := by omega
  have e24 : (sp + 24#64).toNat = sp.toNat + 24 := toNat_off (by omega)
  rv_symTH hp stop [612] with [hL] using [hDl]
  all_goals try first
    | exact hpc.1.1
    | exact hpc.1.2.1
    | exact hpc.1.2.2.1
    | exact hpc.1.2.2.2.2.2.2.2.2.2.2.1
    | exact hpc.1.2.2.2.2.2.2.2.2.2.2.2.1
    | exact hpc.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    | exact hpc.1.2.2.2.2.2.2.2.2.2.2.2.2.2
    | exact hpc.1.2.2.2.2.2.1.1
    | exact hpc.1.2.2.2.2.2.1.2
    | exact hpc.2

  · intro fr st r' m' hs _
    exact (deallocStop_false hA4 (List.mem_cons_self ..) (by simp [updReg_apply, Tactic.rf]; exact hqt)
      (by simp [updReg_apply, Tactic.rf]; rw [Nat.mod_eq_of_lt (by omega), show 8 * ws.length + 9 =
        9 + 8 * ws.length by omega, align9 (by omega)]) hs).elim
  all_goals obtain ⟨l₂, hdl, hsz, -, hA6, hF6⟩ := dealloc_site (offs_of_image hae) hA4 (List.mem_cons_self ..)
                (by exact hA8) (by exact eqn) (by exact (show alignSize (BitVec.ofNat 64 (8 * ws.length) +
                  9#64).toNat = 16 + 8 * ws.length by rw [e9', align9 (by omega)])) hret1_14 hret1_16 hAa rfl
  all_goals rw [List.erase_cons_head] at hA6 hF6
  all_goals have hS40' : m1.getMem (sp + 40#64) = BitVec.ofNat 64 ws.length := by
              rw [hret1_14 _ fun h => ?_]; exact hS40
              rcases h with h | h | ⟨g, hg, hm⟩ | h | ⟨l', hl', g, hg, hm⟩
              · simp [updReg_apply, Tactic.rf] at h; omega
              · simp [updReg_apply, Tactic.rf] at h
                have := congrArg BitVec.toNat h; rw [e40, toNat_off (by rw [hA8]; omega), hA8] at this; omega
              · have := hA4.1.2.2.1.hole g hg; rw [hA4.1.2.1] at this
                simp only [Hole.Mem, Hole.stop] at hm this; omega
              · have h2 : (sp + 40#64).toNat < (BitVec.ofNat 64 q).toNat +
                    alignSize (BitVec.ofNat 64 (8 * ws.length) + 9#64).toNat := h.2
                rw [eqn, e40, e9', align9 (by omega)] at h2; omega
              · simp only [updReg_apply, Tactic.rf, reduceCtorEq, ite_false, eqn, e9'] at hl'
                rw [align9 (by omega), hdl] at hl'
                cases hl'
                have := hA6.1.2.2.1.hole g hg; rw [hA6.1.2.1] at this
                simp only [Hole.Mem, Hole.stop] at hm this; omega
  -- `nb`, the outer vector
  all_goals simp only [hS40', hnbF] at hc ⊢
  all_goals try (exfalso; revert hc; simp (disch := omega) only [← BitVec.toNat_inj, toNat_ofNat_lt]; omega)
  simp only [slot24' (show 24 * ((ws.length + 16383) / 16384) < 2 ^ 64 by omega)]
  have hA7 : AllocAt env.alloc (((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) - r1 .x11)).setMem (sp + 24#64) 8#64))
      ⟨l₂, h₁.used - (16 + 8 * ws.length)⟩ E :=
    allocAt_keep hA6 ((FrameW.refl _ _).setMem (a := sp + 24#64) rfl) fun a ha => by
      subst ha; exact ⟨by omega, by omega⟩
  obtain ⟨⟨hb7, ht7, hc7, hu7⟩, hm71, hm72, hm73, hm74, hm75, hm76⟩ := id hA7
  have hNH := newHeadT_eq hal1 hdl
  -- the memory: the frames since `M`, the high stack kept
  let Wl : Word → Prop := fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ E, ¬ b.Mem a.toNat)
  have hWl : ∀ a, Wl a → WrN env sp E a := fun a h => by
    rcases h with h | h | h
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hF6' := hF6.mono (W' := Wl) fun a h => by
    rcases h with h | h | h | ⟨h1, h2', h3⟩
    · exact .inl ⟨h.1, by simp [updReg_apply, Tactic.rf] at h; omega⟩
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h1, h2', fun b hb' hm => h3 ⟨b, hb', by simp, hm⟩⟩)
  have hhi : ∀ a : Word, sp.toNat ≤ a.toNat → a.toNat < sp.toNat + 0x130 → a ≠ sp + 24#64 →
      ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) -
        r1 .x11)).setMem (sp + 24#64) 8#64).getMem a = M'.getMem a := fun a h1 h2' h3 => by
    rw [MachineState.getMem_setMem_ne h3, hF6' a ?_]
    rintro (h | h | ⟨-, h4, -⟩) <;> omega
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ => Tactic.ne_of_toNat
  refine hk h₁.list l₂ _ _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hNH, hA7,
    (hF.trans hF6' hWl).trans ((FrameW.refl (WrN env sp E) _).setMem (a := sp + 24#64) (v := 8#64)
      (.inl ⟨by omega, by omega⟩)) fun _ h => h, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhi _ (by rw [e16]; omega) (by rw [e16]; omega) (ne _ _ (by rw [e16, e24]; omega))]; exact hS16
  · rw [hhi _ (by rw [e40]; omega) (by rw [e40]; omega) (ne _ _ (by rw [e40, e24]; omega))]; exact hS40
  · refine ⟨hIV.1, bytesKeep hIV.2 fun b hb1 hb2 => ?_⟩
    have h32 : (fiatShamirIvRust ws).length = 32 := hIV.1
    rw [e96] at hb1 hb2
    rw [h32] at hb2
    rw [hhi _ (by omega) (by omega) (ne _ _ (by rw [e24]; omega))]
  · rv_staticTH
  · rv_closeTH

set_option rv_sym.heap true in
/-- **The outer vector** (labels 306 to 316): `__rust_alloc(24 nb, 8)`, the outer loop's registers and slots: from
`IvMid2` to `OutHd 0`, or a stop only where `newHeadT` is `none`. -/
theorem iv_outer {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needA needC needK needD : Nat} (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp res base : Word} {ws : List Word}
    {E : List Hole} {h₀ : LHeap} {M0 M : MachineState} {l₁ l₂ : HoleList} {u : Nat} {R : Reg → Word}
    {M' : MachineState} (hv : validEncodingRust ws = true) (hV : VFrame env sp M0 M)
    (hIn : InputAt env sp E M base ws) (hw : WindowsH env sp M)
    (hm : IvMid2 env L sp res base ws E h₀ M l₁ l₂ u R M')
    (hsl : env.stackLimit.toNat + max needA (max needC (max needK needD)) ≤ sp.toNat)
    (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hal : sp.toNat % 16 = 0)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → newHeadT ws h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ bp R' M', OutHd env sp res base bp ws E h₀ M0 0 R' M' →
      (∃ l₁ o pk₀, newHeadT ws h₀.list = some (l₁, o, pk₀) ∧
        o.size = alignSize (24 * (chunksW 16384 ws).length)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 634, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 612, ret, top⟩ :: rest, R, M'⟩ := by
  obtain ⟨hR, hNH, hA7, hF2, hS16, hS40, hIV, hSt, hcd⟩ := hm
  have hw' := hw.after hcd
  clear hw
  obtain ⟨hlk, hk30⟩ := valid_length hv
  have hk30' := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk30
  have hpos : 1 ≤ 2 ^ Nat.log2 (ws.length / 16) := Nat.one_le_two_pow
  have hfit := hIn.fit
  have hwf := hw'.winFacts
  unfold WinFacts at hwf
  have hnb := nb_eq ws
  have hnb1 : 1 ≤ (ws.length + 16383) / 16384 := by omega
  have hnbl : (ws.length + 16383) / 16384 ≤ 2 ^ 20 := by omega
  have e16 : (sp + 16#64).toNat = sp.toNat + 16 := toNat_off (by omega)
  have e24 : (sp + 24#64).toNat = sp.toNat + 24 := toNat_off (by omega)
  have e40 : (sp + 40#64).toNat = sp.toNat + 40 := toNat_off (by omega)
  have e96 : (sp + 96#64).toNat = sp.toNat + 96 := toNat_off (by omega)
  have hAa : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR, hD, (imgFacts hae).1]; rfl
  obtain ⟨⟨hb7, ht7, hc7, hu7⟩, hm71, hm72, hm73, hm74, hm75, hm76⟩ := id hA7
  have hR2 := hra hae ⟨l₂, u⟩ E
  rv_introT hR
  rv_symTH hp stop [634] with [hL] using [hR2]
  all_goals try exact ⟨1, rfl⟩
  all_goals try (rw [toNat_ofNat_lt (by omega)]; simp only [show (8#64 : Word).toNat = 8 from rfl]; omega)
  · intro fr st r' m' ⟨h2', hn⟩ ha
    simp [updReg_apply, Tactic.rf] at hn
    rw [Nat.mod_eq_of_lt (by omega)] at hn
    refine hstop fr st r' m' h2' ?_ ha
    rw [hNH, hnb, galloc_none hn]; rfl
  -- the outer vector `o`
  obtain ⟨p₀, h₃, hga2, hp0, hmem3⟩ := ra_post2 (s := 24 * ((ws.length + 16383) / 16384)) (a := 8)
    (toNat_ofNat_lt (by omega)) rfl hret1_16
  have hg3 := ghost_alloc_fresh (own := []) hA7.1 (le_refl _) ⟨1, rfl⟩ hga2
  obtain ⟨t₂, hal2, hu2⟩ := galloc_some hga2
  have ht2 := (hA7.1.2.2.1.alloc_spec ⟨1, rfl⟩ hal2).1
  subst ht2
  have hNH' : newHeadT ws h₀.list = some (h₃.list, ⟨p₀, alignSize (24 * (chunksW 16384 ws).length)⟩,
      max l₁.hi h₃.list.hi) := by rw [hNH, hnb, hal2]; rfl
  have hob := hg3.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hg3.1.1, hg3.1.2.1] at hob
  simp only [Hole.stop] at hob
  have hp0w : r1 .x10 = BitVec.ofNat 64 p₀ := BitVec.eq_of_toNat_eq (by rw [hp0, toNat_ofNat_lt (by omega)])
  -- the memory: the frames since `M`, the high stack kept
  let Wl : Word → Prop := fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ E, ¬ b.Mem a.toNat)
  have hWl : ∀ a, Wl a → WrN env sp E a := fun a h => by
    rcases h with h | h | h
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hF7 : ∀ a, ¬ Wl a → m1.getMem a = _ := fun a ha => hret1_14 a fun h => ha (by
    rcases h with h | h | h | ⟨h1, h2', h3⟩
    · exact .inl ⟨h.1, by simp [updReg_apply, Tactic.rf] at h; omega⟩
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h1, h2', fun b hb' hm => h3 ⟨b, hb', by simp, hm⟩⟩))
  have hF7h : ∀ a : Word, sp.toNat ≤ a.toNat → a.toNat < sp.toNat + 0x130 → m1.getMem a = M'.getMem a :=
    fun a h1 h2' => hF7 a (by rintro (h | h | ⟨-, h4, -⟩) <;> omega)
  have e8 : (sp + 8#64).toNat = sp.toNat + 8 := toNat_off (by omega)
  have e72 : (sp + 72#64).toNat = sp.toNat + 72 := toNat_off (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ => Tactic.ne_of_toNat
  have hS40'' : m1.getMem (sp + 40#64) = BitVec.ofNat 64 ws.length := by
    rw [hF7h _ (by rw [e40]; omega) (by rw [e40]; omega)]; exact hS40
  obtain ⟨hVf, hVs, hVc⟩ := hV
  have hx9 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = BitVec.ofNat 64 env.alloc.heap :=
    BitVec.eq_of_toNat_eq (by rw [hAa, toNat_ofNat_lt (by have := (imgFacts hae).1; omega)])
  have hFMM : FrameW (WrN env sp E) M (((m1.setMem (sp + 24#64) (r1 .x10)).setMem (sp + 8#64)
      (BitVec.ofNat 64 ((ws.length + 16383) / 16384))).setMem (sp + 72#64) 9223372036854775800#64) := by
    have g3 := hF2.trans (hF7 : FrameW Wl _ m1) hWl
    exact g3.trans ((((FrameW.refl (WrN env sp E) _).setMem (.inl ⟨by omega, by omega⟩)).setMem
      (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩)) fun _ h => h
  have hFM := (hVf.mono fun a h => (.inl h : WrN env sp E a)).trans hFMM fun _ h => h
  have hAM : AllocAt env.alloc (((m1.setMem (sp + 24#64) (r1 .x10)).setMem (sp + 8#64)
      (BitVec.ofNat 64 ((ws.length + 16383) / 16384))).setMem (sp + 72#64) 9223372036854775800#64)
      ⟨h₃.list, h₃.used⟩ (⟨p₀, alignSize (24 * (chunksW 16384 ws).length)⟩ :: [] ++ E) := by
    have := (⟨hg3.1, hmem3⟩ : AllocAt env.alloc m1 h₃ _)
    rw [← hnb] at this
    refine allocAt_keep this ((((FrameW.refl (fun a => a = sp + 24#64 ∨ a = sp + 8#64 ∨ a = sp + 72#64)
      _).setMem (a := sp + 24#64) (.inl rfl)).setMem (a := sp + 8#64) (.inr (.inl rfl))).setMem (a := sp + 72#64)
      (.inr (.inr rfl))) fun a ha => ?_
    rcases ha with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  refine hk (r1 .x10) _ _ ⟨hv, by rw [hnb]; omega, rfl, hx9,
    by show L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 = _; rw [hx9], rfl, rfl,
    by show base = _; simp [baseAt],
    by simp only [Tactic.rf]; rw [hS40'']; simp, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, InputAt.keep hIn (fun b hb => hb) ?_,
    h₃.list, _, _, h₃.list, [], h₃.list.hi, [], h₃.used, hNH', by rw [hp0w, toNat_ofNat_lt (by omega)],
    by simp [blocksTE], hAM, ⟨rfl, fun j hj => absurd hj (by simp)⟩, List.Perm.nil, hFM, ?_, ?_⟩
    ⟨_, _, _, hNH', rfl⟩
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e8, e72]; omega)), MachineState.getMem_setMem_eq, hnb]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e16, e72]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e16, e8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e16, e24]; omega)),
      hF7h _ (by rw [e16]; omega) (by rw [e16]; omega)]
    exact hS16
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e24, e72]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e24, e8]; omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e40, e72]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e40, e8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e40, e24]; omega))]
    exact hS40''
  · rw [MachineState.getMem_setMem_eq]
  · refine ⟨hIV.1, bytesKeep hIV.2 fun b hb1 hb2 => ?_⟩
    have h32 : (fiatShamirIvRust ws).length = 32 := hIV.1
    rw [e96] at hb1 hb2
    rw [h32] at hb2
    rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e72]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e24]; omega)),
      hF7h _ (by omega) (by omega)]
  · exact hFMM
  · rv_staticTH
  · rv_closeTH

/-- **The IV and the outer vector** (labels 255 to 316): `__rust_alloc(9 + 8 len, 1)`, `TAG` (from the static data,
below the stack and above the heap) and the words copied, `keccak_hash` into the frame, the preimage freed
(`deallocate`, `used -=`), `nb`, `__rust_alloc(24 nb, 8)`, the outer loop's registers and slots: to `OutHd 0`, the
trace `newHeadT`'s exactly, or a stop only where `newHeadT` is `none`. -/
theorem iv_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (htag0 : (L.d_c9_3a1b317b.addr, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (L.d_c9_3a1b317b.addr + 8#64, 0x31#64) ∈ env.data)
    (htagR : env.alloc.top ≤ L.d_c9_3a1b317b.addr.toNat ∧ L.d_c9_3a1b317b.addr.toNat + 16 ≤ env.stackLimit.toNat)
    {needA needC needK : Nat} (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hcpy : MemcpyGH env p L.memcpy.idx needC) (hkec : KeccakH env p L.keccakHash.idx needK)
    {needD : Nat} (hdea : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {sp res base : Word} {ws : List Word} {E : List Hole} {h₀ : LHeap} {M0 : MachineState} {R : Reg → Word}
    {M : MachineState} (hok : VOk env sp res base ws M0 R M) (hA : AllocAt env.alloc M h₀ E)
    (hIn : InputAt env sp E M base ws) (hw : WindowsH env sp M)
    (hsl : env.stackLimit.toNat + max needA (max needC (max needK needD)) ≤ sp.toNat)
    (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hal : sp.toNat % 16 = 0)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → newHeadT ws h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ bp R' M', OutHd env sp res base bp ws E h₀ M0 0 R' M' →
      (∃ l₁ o pk₀, newHeadT ws h₀.list = some (l₁, o, pk₀) ∧
        o.size = alignSize (24 * (chunksW 16384 ws).length)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 634, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 510, ret, top⟩ :: rest, R, M⟩ :=
  iv_pre hp hL hae htag0 htag1 htagR hra hcpy hkec hok hA hIn hw hsl hsp hal hstop fun _ _ _ _ h1 =>
    iv_free hp hL hae hD hdea hok.1 h1 hw hsl hsp hal fun _ _ _ _ _ h2 =>
      iv_outer hp hL hae hD hra hok.1 hok.2.2.2.2.2.2.2 hIn hw h2 hsl hsp hal hstop hk


end Rv64mc.ProofF.BytecodeNew.Front

/-- info: 'Rv64mc.ProofF.BytecodeNew.Front.iv_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Front.iv_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Front.iv_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Front.iv_pre

/-- info: 'Rv64mc.ProofF.BytecodeNew.Front.iv_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Front.iv_free

/-- info: 'Rv64mc.ProofF.BytecodeNew.Front.iv_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Front.iv_outer
