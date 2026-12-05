/-
  Rv64mcFaithful.ProofF.Main.P3Defs

  **What the openings' loop steps share.** The boundary at label 384 (`X384`, not a frozen cut): a phase's paths all
  built (by the empty phase at 376 to 383, or by the last path's end at 374 to 375), before its header is stored into
  the outer buffer. The budget obligations of the paths' and the path's allocations (`PathsFits` at 187, `LeafFits`
  at 217, `SibsFits` at 254), proved apart in `P3Budget`. A buffer's filled prefix kept where its words and its
  elements' blocks agree (`BufPre.agree`), grown by one element (`BufPre.snoc`), and a `Vec` from its header and its
  full buffer (`vecAtH_of_bufPre`).

  ## Main definitions

  * `X384`, `PathsFits`, `LeafFits`, `SibsFits`

  ## Main results

  * `agree_of_disj`, `BufPre.agree`, `BufPre.snoc`, `outer_blk`, `ne_own`, `HeapM.notMem`, `BufPre.keepW`,
    `vecAtH_of_bufPre`, `phaseAt_el`, `pathAt_el`
  * `phasesSpent_snoc'`, `pathsSpent_push'`
-/

import Rv64mcFaithful.ProofF.Main.P3Loop
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut

/-! ## The boundary at 384 -/

section X

variable (env : EnvH) (words : List Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
  (regs : Reg → Word) (m : MachineState)

/-- **Label 384, a phase's paths built**: phase `acc.length` of `nph` with its paths `ph` in their buffer (pointer at
`0x48`, capacity at `0x18`, `s11` the count), the outer buffer at `s0` holding the phases before, the stream's
pointer saved at `0x30` (`s8`, `s9` its length), the reader at the next phase (`s7`, `s10` the words left). -/
structure X384 (h : Head) (b : Model.BytecodeRust) (bbs bst bop bpa : List Hole) (nph : Nat)
    (acc : List (List Opening)) (ph : List Opening) : Prop where
  hd : Hd env words R0 m0 regs m h.bytecode h.publicInput b bbs
  stream : regs .x24 = BitVec.ofNat 64 h.stream.length ∧ regs .x25 = regs .x24 ∧
    BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = []) m (m.getMem (sl R0 0x30))
      h.stream.length h.stream bst
  phase : acc.length < nph ∧ m.getMem (sl R0 0x20) = BitVec.ofNat 64 acc.length ∧
    regs .x21 = BitVec.ofNat 64 nph ∧ m.getMem (sl R0 0x50) = BitVec.ofNat 64 nph ∧ regs .x19 = 1#64
  outer : BufPre GenF.Layouts.Vec.byteSize PhaseAtH m (regs .x8) nph acc bop
  paths : m.getMem (sl R0 0x18) = BitVec.ofNat 64 ph.length ∧ regs .x27 = BitVec.ofNat 64 ph.length ∧
    BufPre GenF.Layouts.MerklePath.byteSize PathAtH m (m.getMem (sl R0 0x48)) ph.length ph bpa
  bound : m.getMem (sl R0 0x28) = 0x0249249249249249#64
  reader : ∃ pos, Rd words (.phase h (nph - acc.length - 1) (acc ++ [ph])) pos (regs .x23) (regs .x26)
  heap : HeapM env live m (bbs ++ bst ++ bop ++ bpa) (phasesSpent h nph (acc ++ [ph]))

end X

/-! ## The budget obligations (proved apart, `P3Budget`) -/

/-- **Room for a phase's paths' vector** (label 187, its `halt` at 189): on a decodable input whose bytecode
`Bytecode::new` prepares, the paths' vector of a phase within `decodeP` (`Budget.paths_le`). -/
def PathsFits : Prop :=
  ∀ (words : List Word) (hh : Head) (nph npa : Nat) (q : Loop) (r : List Word) (b : Model.BytecodeRust),
    Tracks words (.path q) r → newOf hh.bytecode = some b → q.head = hh → q.phases + 1 + q.acc.length = nph →
      q.paths + q.pacc.length = npa → decodeInput words ≠ none → pathsSpent hh nph npa q ≤ decodeP words

/-- **Room for a leaf** (label 217, its `halt` at 219, `Budget.leaf_le`). -/
def LeafFits : Prop :=
  ∀ (words : List Word) (hh : Head) (nph npa : Nat) (q : Loop) (idx l : Nat) (r : List Word)
    (b : Model.BytecodeRust), Tracks words (.leaf q idx l) r → newOf hh.bytecode = some b → q.head = hh →
      q.phases + 1 + q.acc.length = nph → q.paths + 1 + q.pacc.length = npa → decodeInput words ≠ none →
        pathsSpent hh nph npa q + vecBytes l 8 ≤ decodeP words

/-- **Room for a path's siblings** (label 254, its `halt` at 256, `Budget.sibs_le`). -/
def SibsFits : Prop :=
  ∀ (words : List Word) (hh : Head) (nph npa : Nat) (q : Loop) (idx : Nat) (leaf : List K) (hs : Nat)
    (sacc : List Digest) (r : List Word) (b : Model.BytecodeRust),
    Tracks words (.sib q idx leaf (hs - sacc.length) sacc) r → newOf hh.bytecode = some b → q.head = hh →
      q.phases + 1 + q.acc.length = nph → q.paths + 1 + q.pacc.length = npa → sacc.length ≤ hs →
        decodeInput words ≠ none → pathsSpent hh nph npa q + vecBytes leaf.length 8 + vecBytes hs 32 ≤ decodeP words

/-! ## The counts -/

/-- **A phase built**: what its paths spent is the phase's share (`Budget.phasesSpent_snoc`, restated here since
the safety parts do not import `Budget`). -/
theorem phasesSpent_snoc' (hh : Head) (nph : Nat) (q : Loop) :
    phasesSpent hh nph (q.acc ++ [q.pacc]) = pathsSpent hh nph q.pacc.length q := by
  simp only [phasesSpent, pathsSpent, phaseBytes, pathCounts, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.length_map]
  omega

/-- **A path built**: its leaf and siblings added (`Budget.pathsSpent_push`). -/
theorem pathsSpent_push' (hh : Head) (nph npa : Nat) (q : Loop) (idx : Nat) (leaf : List K) (path : List Digest) :
    pathsSpent hh nph npa (q.push idx leaf path) = pathsSpent hh nph npa q + pathBytes leaf.length path.length := by
  simp only [pathsSpent, Loop.push, pathCounts, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil]
  omega

/-! ## Buffers kept and grown -/

/-- **A block apart from what a frame writes agrees**, from its address down to the doubleword. -/
theorem agree_of_disj {M M' : MachineState} {W : Word → Prop} {blk b : Hole} (hf : FrameW W M M')
    (hW : ∀ a, W a → blk.Mem a.toNat) (hd : Disj b blk) (ha : b.addr % 8 = 0) :
    Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := fun x h1 h2 => hf x fun hx => by
  have := hW x hx
  unfold Hole.Mem Hole.stop at this
  unfold Disj Hole.stop at hd
  omega

/-- **A buffer's filled prefix kept** where the prefix's words and every block but the buffer's agree, each element
kept where its words and its blocks agree. -/
theorem BufPre.agree {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    {M M' : MachineState} {ptr : Word} {cap : Nat} {xs : List α} {bs : List Hole}
    (h : BufPre sz El M ptr cap xs bs) (hsz : 0 < sz) (hsz8 : sz % 8 = 0) (hal : ptr.toNat % 8 = 0)
    (hnd : bs.Nodup) (hpre : Agree M M' ptr.toNat (ptr.toNat + sz * xs.length))
    (hb : ∀ b ∈ bs, b ≠ ⟨ptr.toNat, alignSize (sz * cap)⟩ → Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (hel : ∀ (p : Word) (x : α) (eb : List Hole), p.toNat % 8 = 0 → p.toNat + sz < 2 ^ 64 →
      Agree M M' p.toNat (p.toNat + sz) →
      (∀ b ∈ eb, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) → El M p x eb → El M' p x eb) :
    BufPre sz El M' ptr cap xs bs := by
  obtain ⟨buf, ebs, hle, hcap, hov, hB, h8, hlen, he, rfl⟩ := h
  refine ⟨buf, ebs, hle, hcap, hov, hB, h8, hlen, fun k hk hk' => ?_, rfl⟩
  have hkc : sz * k + sz ≤ sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
  have hkc' : sz * xs.length ≤ sz * cap := Nat.mul_le_mul_left _ hle
  have hpk : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_ofNat (by omega)
  have hmem : ebs[k] ∈ ebs := List.getElem_mem hk'
  have hk8 : (sz * k) % 8 = 0 := by rw [Nat.mul_mod, hsz8, Nat.zero_mul, Nat.zero_mod]
  refine hel _ _ _ (by rw [hpk]; omega) (by rw [hpk]; omega) (hpre.mono (by rw [hpk]; omega) (by rw [hpk]; omega))
    (fun b hb' => hb b ?_ ?_) (he k hk hk')
  · exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, hmem, hb'⟩)
  · intro he'
    have hbf : b ∈ ebs.flatten := List.mem_flatten.2 ⟨_, hmem, hb'⟩
    rcases hB with ⟨h0, rfl⟩ | ⟨-, blk, rfl, hba, hbs⟩
    · have := Nat.mul_le_mul_left sz (show 1 ≤ cap by omega); omega
    · have : b = blk := by rw [he']; cases blk; simp_all
      exact List.disjoint_of_nodup_append hnd (List.mem_singleton.2 this) hbf

/-- **A buffer's filled prefix grown by one element** at the next slot. -/
theorem BufPre.snoc {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {ptr : Word} {cap : Nat} {xs : List α} {bs : List Hole} {x : α} {eb : List Hole}
    (h : BufPre sz El M ptr cap xs bs) (hl : xs.length < cap)
    (hx : El M (ptr + BitVec.ofNat 64 (sz * xs.length)) x eb) : BufPre sz El M ptr cap (xs ++ [x]) (bs ++ eb) := by
  obtain ⟨buf, ebs, -, hcap, hov, hB, h8, hlen, he, rfl⟩ := h
  have ha := Rv64mc.ProofF.Layout.ArrH.snoc (sz := sz) (El := El) ⟨hlen, he⟩ hx
  exact ⟨buf, ebs ++ [eb], by simp; omega, hcap, hov, hB, h8, ha.1, ha.2, by simp⟩

/-- **A nonempty buffer's block**, the first it owns. -/
theorem outer_blk {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {ptr : Word} {cap : Nat} {xs : List α} {bs : List Hole} (h : BufPre sz El M ptr cap xs bs) (hsz : 0 < sz)
    (hc : 0 < cap) : ⟨ptr.toNat, alignSize (sz * cap)⟩ ∈ bs ∧ ptr.toNat + sz * cap < 2 ^ 64 := by
  obtain ⟨buf, ebs, -, -, hov, hB, -, -, -, rfl⟩ := h
  rcases hB with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbs⟩
  · have := Nat.mul_le_mul_left sz (show 1 ≤ cap by omega); omega
  · refine ⟨?_, hov⟩
    have : blk = ⟨ptr.toNat, alignSize (sz * cap)⟩ := by cases blk; simp_all
    rw [← this]; simp

/-- Two members of the halves of a duplicate-free list differ. -/
theorem ne_own {l1 l2 : List Hole} {x y : Hole} (h : (l1 ++ l2).Nodup) (hx : x ∈ l1) (hy : y ∈ l2) : x ≠ y :=
  fun e => List.disjoint_of_nodup_append h hx (e ▸ hy)

/-- A block of a heap cut misses every byte of another. -/
theorem HeapM.notMem {env : EnvH} {live own : List Hole} {m : MachineState} {S : Nat} (h : HeapM env live m own S)
    {x y : Hole} (hx : x ∈ own) (hy : y ∈ own) (hne : x ≠ y) {n : Nat} (hn : y.Mem n) : ¬ x.Mem n := by
  have := Rv64mc.ProofF.Main.HeapM.disj h hx hy hne
  unfold Disj Hole.stop at this
  unfold Hole.Mem Hole.stop at hn ⊢
  omega

/-- **A buffer kept by a frame missing every block it owns** (each block 8-aligned): its filled prefix, from each
element kept where its words and its blocks agree. -/
theorem BufPre.keepW {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    {M M' : MachineState} {ptr : Word} {cap : Nat} {xs : List α} {bs : List Hole} {W : Word → Prop}
    (h : BufPre sz El M ptr cap xs bs) (hsz : 0 < sz) (hsz8 : sz % 8 = 0) (hal : ∀ b ∈ bs, b.addr % 8 = 0)
    (hnd : bs.Nodup) (hf : FrameW W M M') (hW : ∀ a, W a → ∀ b ∈ bs, ¬ b.Mem a.toNat)
    (hel : ∀ (p : Word) (x : α) (eb : List Hole), p.toNat % 8 = 0 → p.toNat + sz < 2 ^ 64 →
      Agree M M' p.toNat (p.toNat + sz) →
      (∀ b ∈ eb, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) → El M p x eb → El M' p x eb) :
    BufPre sz El M' ptr cap xs bs := by
  have hagb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb y h1 h2 =>
    hf y fun hy => hW y hy b hb (by have := hal b hb; unfold Hole.Mem Hole.stop; omega)
  by_cases hc : cap = 0
  · have h0 : xs = [] := by
      obtain ⟨-, -, hle, -⟩ := h; exact List.eq_nil_of_length_eq_zero (by omega)
    have hp8 : ptr = 8#64 := by obtain ⟨-, -, -, -, -, -, h8, -⟩ := h; exact h8 hc
    refine BufPre.agree h hsz hsz8 (by rw [hp8]; rfl) hnd (fun y h1 h2 => by subst h0; simp at h2; omega)
      (fun b hb _ => hagb b hb) hel
  · obtain ⟨hbO, hov⟩ := outer_blk h hsz (by omega)
    have hle : sz * xs.length ≤ sz * cap := by obtain ⟨-, -, hle, -⟩ := h; exact Nat.mul_le_mul_left _ hle
    have := le_alignSize (sz * cap)
    refine BufPre.agree h hsz hsz8 (hal _ hbO) hnd (fun y h1 h2 => hf y fun hy => hW y hy _ hbO ?_)
      (fun b hb _ => hagb b hb) hel
    unfold Hole.Mem Hole.stop; dsimp only; omega

/-- **A `Vec` from its header and its buffer.** -/
theorem vecAtH_of_bufPre {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {a ptr : Word} {cap : Nat} {xs : List α} {bs : List Hole} (h : BufPre sz El M ptr cap xs bs)
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap)
    (hp : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr)
    (hn : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length) :
    VecAtH sz El M a xs bs := by
  obtain ⟨buf, ebs, hle, hcap, hov, hB, -, hlen, he, rfl⟩ := h
  exact ⟨cap, ptr, buf, ebs, hc, hp, hn, hle, hcap, hov, hB, hlen, he, rfl⟩

/-- **A phase kept** where its 24 bytes and its blocks agree. -/
theorem phaseAt_el {M M' : MachineState} (p : Word) (x : List Opening) (eb : List Hole)
    (h1 : p.toNat + GenF.Layouts.Vec.byteSize < 2 ^ 64) (h2 : Agree M M' p.toNat (p.toNat + GenF.Layouts.Vec.byteSize))
    (h3 : ∀ b ∈ eb, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) (he : PhaseAtH M p x eb) : PhaseAtH M' p x eb := by
  simp only [GenF.Layouts.Vec.byteSize] at h1 h2
  refine PhaseAtH.agree he ?_ ?_ ?_ h3 <;>
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] <;>
    exact h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

/-- **A path kept** where its 56 bytes (from a doubleword) and its blocks agree. -/
theorem pathAt_el {M M' : MachineState} (p : Word) (x : Opening) (eb : List Hole) (hal : p.toNat % 8 = 0)
    (h1 : p.toNat + GenF.Layouts.MerklePath.byteSize < 2 ^ 64)
    (h2 : Agree M M' p.toNat (p.toNat + GenF.Layouts.MerklePath.byteSize))
    (h3 : ∀ b ∈ eb, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) (he : PathAtH M p x eb) : PathAtH M' p x eb :=
  PathAtH.agree he h1 (h2.mono (by omega) le_rfl) h3

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.BufPre.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BufPre.agree

end Rv64mc.ProofF.Main
