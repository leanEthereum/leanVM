/-
  Rv64mcFaithful.ProofF.Drop.DropGlueLayout.Sub

  **A sub-drop inside `drop_glue::<Layout>`**: the call of `drop_glue::<Vec<Vec<Form>>>` (a table's flushes) or of
  `drop_glue::<Vec<BusBlock>>` (a bus side) on a vector `x` whose blocks lead the blocks still to free.

  * **Congruence** (`ovB_congr`, `ovOk_congr`): the callee reads its blocks from the memory at the call, `M`, which
    agrees with the entry's `m` on the vector's header and on every word of its blocks (`HS` keeps those, `Ag`), so
    its `ovB k M x` and `ovOk k M x` are the entry's.
  * **The call's contract** (`sub_contract`): `DropSpecG`'s, as a `HoldsTH` from an irreducible precondition
    (`SubPre`: the callee's precondition with its own blocks named `B`), so that the executor leaves it whole.
  * **After the call** (`hs_sub`): the heap's state `HS` without `B`, and the callee's frame inside the caller's.

  ## Main definitions

  * `Ag`, `AgH`, `SubPre`

  ## Main results

  * `mem_seqB`, `seqB_congr`, `vecB_congr`, `agH_elem`, `ag_elem`, `usizeB_congr`, `formB_congr`, `formsB_congr`,
    `formsOk_congr`, `ovB_congr`, `ovOk_congr`
  * `subPre_intro`, `sub_contract`, `hs_sub`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared (HS le_alignSize)

/-- `M` reads as `m` at every word starting in a block of `S`. -/
def Ag (M m : MachineState) (S : List Hole) : Prop :=
  ∀ b ∈ S, ∀ y, b.addr ≤ y → y < b.stop → memNat M y = memNat m y

/-- `M` reads as `m` at a vector header's three words at `a`. -/
def AgH (M m : MachineState) (a : Nat) : Prop :=
  memNat M a = memNat m a ∧ memNat M (a + 8) = memNat m (a + 8) ∧ memNat M (a + 16) = memNat m (a + 16)

theorem mem_seqB {f : Nat → List Hole} {sz : Nat} :
    ∀ {n c j : Nat}, j < n → ∀ {b : Hole}, b ∈ f (c + sz * j) → b ∈ seqB f c sz n
  | 0, _, _, hj, _, _ => absurd hj (by omega)
  | n + 1, c, 0, _, _, hb => by simp only [seqB, List.mem_append]; exact .inl (by simpa using hb)
  | n + 1, c, j + 1, hj, _, hb => by
    simp only [seqB, List.mem_append]
    refine .inr (mem_seqB (c := c + sz) (j := j) (by omega) ?_)
    rwa [show c + sz + sz * j = c + sz * (j + 1) by ring]

theorem seqB_congr {f g : Nat → List Hole} {sz : Nat} :
    ∀ {n c : Nat}, (∀ j < n, f (c + sz * j) = g (c + sz * j)) → seqB f c sz n = seqB g c sz n
  | 0, _, _ => rfl
  | n + 1, c, h => by
    simp only [seqB]
    rw [show f c = g c by simpa using h 0 (by omega), seqB_congr fun j hj => ?_]
    rw [show c + sz + sz * j = c + sz * (j + 1) by ring]; exact h (j + 1) (by omega)

variable {M m : MachineState}

theorem vecB_congr {sz : Nat} {fM fm : Nat → List Hole} {a : Nat} (hh : AgH M m a)
    (hel : ∀ j < hlen m a, fM (hptr m a + sz * j) = fm (hptr m a + sz * j)) : vecB sz fM M a = vecB sz fm m a := by
  obtain ⟨h0, h8, h16⟩ := hh
  have e0 : hcap M a = hcap m a := h0
  have e8 : hptr M a = hptr m a := h8
  have e16 : hlen M a = hlen m a := h16
  simp only [vecB, e0, e8, e16]
  rw [seqB_congr hel]

/-- An element's blocks are among its vector's. -/
theorem mem_vecB {sz : Nat} {f : Nat → List Hole} {a j : Nat} (hj : j < hlen m a) {b : Hole}
    (hb : b ∈ f (hptr m a + sz * j)) : b ∈ vecB sz f m a :=
  List.mem_append_left _ (mem_seqB hj hb)

/-- **An element's header words lie in its vector's buffer.** -/
theorem agH_elem {sz : Nat} {f : Nat → List Hole} {a : Nat} (hag : Ag M m (vecB sz f m a))
    (hok : hlen m a ≤ hcap m a) (hsz : 24 ≤ sz) {j : Nat} (hj : j < hlen m a) : AgH M m (hptr m a + sz * j) := by
  have hc : hcap m a ≠ 0 := by omega
  have hB : (⟨hptr m a, alignSize (sz * hcap m a)⟩ : Hole) ∈ vecB sz f m a := by
    simp [vecB, oldBlocks, hc]
  have hal := le_alignSize (sz * hcap m a)
  have hm : sz * (j + 1) ≤ sz * hcap m a := Nat.mul_le_mul_left _ (by omega)
  have hm' : sz * (j + 1) = sz * j + sz := by ring
  have g := fun o (ho : o + 8 ≤ 24) => hag _ hB (hptr m a + sz * j + o) (by dsimp only; omega)
    (by simp only [Hole.stop]; omega)
  exact ⟨by simpa using g 0 (by omega), g 8 (by omega), g 16 (by omega)⟩

theorem ag_elem {sz : Nat} {f : Nat → List Hole} {a : Nat} (hag : Ag M m (vecB sz f m a)) {j : Nat}
    (hj : j < hlen m a) : Ag M m (f (hptr m a + sz * j)) :=
  fun b hb => hag b (mem_vecB hj hb)

theorem usizeB_congr {t : Nat} (hh : AgH M m t) : usizeB M t = usizeB m t := by
  obtain ⟨h0, h8, -⟩ := hh
  simp only [usizeB, hcap, hptr, h0, h8]

theorem formB_congr {e : Nat} (hh : AgH M m e) (hok : formOk m e) (hag : Ag M m (formB m e)) :
    formB M e = formB m e :=
  vecB_congr hh fun _ hj => usizeB_congr (agH_elem hag hok (by norm_num) hj)

theorem formsB_congr {x : Nat} (hh : AgH M m x) (hok : formsOk m x) (hag : Ag M m (formsB m x)) :
    formsB M x = formsB m x :=
  vecB_congr hh fun j hj => formB_congr (agH_elem hag hok.1 (by norm_num) hj) (hok.2 j hj) (ag_elem hag hj)

theorem formsOk_congr {x : Nat} (hh : AgH M m x) (hok : formsOk m x) (hag : Ag M m (formsB m x)) :
    formsOk M x := by
  obtain ⟨h0, h8, h16⟩ := hh
  have e0 : hcap M x = hcap m x := h0
  have e8 : hptr M x = hptr m x := h8
  have e16 : hlen M x = hlen m x := h16
  refine ⟨by rw [e0, e16]; exact hok.1, fun j hj => ?_⟩
  rw [e16] at hj
  rw [e8]
  obtain ⟨g0, -, g16⟩ := agH_elem hag hok.1 (by norm_num) hj
  have := hok.2 j hj
  unfold formOk hlen hcap at this ⊢
  rw [g0, g16]; exact this

/-- **The callee's blocks are the entry's.** -/
theorem ovB_congr {k x : Nat} (hk : k = 3 ∨ k = 4) (hh : AgH M m x) (hok : ovOk k m x) (hag : Ag M m (ovB k m x)) :
    ovB k M x = ovB k m x :=
  vecB_congr hh fun j hj => formsB_congr (agH_elem hag hok.1 (os_bd hk).1 hj) (hok.2 j hj) (ag_elem hag hj)

/-- **The callee's lengths are the entry's.** -/
theorem ovOk_congr {k x : Nat} (hk : k = 3 ∨ k = 4) (hh : AgH M m x) (hok : ovOk k m x) (hag : Ag M m (ovB k m x)) :
    ovOk k M x := by
  obtain ⟨h0, h8, h16⟩ := hh
  have e0 : hcap M x = hcap m x := h0
  have e8 : hptr M x = hptr m x := h8
  have e16 : hlen M x = hlen m x := h16
  refine ⟨by rw [e0, e16]; exact hok.1, fun j hj => ?_⟩
  rw [e16] at hj
  rw [e8]
  exact formsOk_congr (agH_elem hag hok.1 (os_bd hk).1 hj) (hok.2 j hj) (ag_elem hag hj)

/-! ## The call -/


/-- **A sub-drop's precondition**, its own blocks named `B`: `DropSpecG`'s at the live set `lv`, owning `B`, the top
at most `τ`. Irreducible, so that the executor leaves it whole at a call. -/
@[irreducible] def SubPre (env : EnvH) (k : Nat) (lv B : List Hole) (τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  (HdrAt lv (ovB k m (regs .x10).toNat) (regs .x2) (regs .x10).toNat ∧ ovOk k m (regs .x10).toNat ∧
    (ovB k m (regs .x10).toNat).Nodup ∧ ∀ b ∈ ovB k m (regs .x10).toNat, b ∈ B) ∧
    HeapPre env.alloc lv B τ m ∧ ovB k m (regs .x10).toNat = B

theorem subPre_intro {env : EnvH} {k : Nat} {lv B : List Hole} {τ : Nat} {regs : Reg → Word}
    (h : (HdrAt lv (ovB k M (regs .x10).toNat) (regs .x2) (regs .x10).toNat ∧ ovOk k M (regs .x10).toNat ∧
      (ovB k M (regs .x10).toNat).Nodup ∧ ∀ b ∈ ovB k M (regs .x10).toNat, b ∈ B) ∧
      HeapPre env.alloc lv B τ M ∧ ovB k M (regs .x10).toNat = B) : SubPre env k lv B τ regs M := by
  unfold SubPre; exact h

/-- **A sub-drop's contract** with its blocks named `B`. -/
theorem sub_contract {env : EnvH} {p : Lprog (Op Reg) Reg} {f k need : Nat} (hV : DropSpecG env p f k need)
    (lv B : List Hole) (τ : Nat) :
    HoldsTH env p f need (SubPre env k lv B τ) (fun _ _ _ m' => HeapPost env.alloc lv B τ 0 (DropPost lv B) m')
      (HeapW env lv B fun _ _ _ => False) := by
  refine HoldsTH.of_forall (X := Unit) (fun _ => hV lv B τ) fun _ regs m _ hP => ?_
  unfold SubPre at hP
  obtain ⟨hpre, hH, hB⟩ := hP
  exact ⟨(), ⟨hpre, hH⟩, fun _ _ h => by rw [hB] at h; exact h, fun _ h => h, fun _ _ h => h⟩

/-- **The words of the blocks in use read as at the entry** (`HS`'s last fact, as `Ag`). -/
theorem ag_of_kp {env : EnvH} (hae : env.alloc = AllocEnv.image) {h : LHeap} {lv S : List Hole}
    (hat : AllocAt env.alloc M h lv) (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a)
    (hS : ∀ b ∈ S, b ∈ lv) : Ag M m S := by
  intro b hb y h1 h2
  have hk := hat.1.2.2.1.block b (hS b hb)
  have ht := hat.1.2.1
  rw [hae] at ht
  simp only [AllocEnv.image, Hole.stop] at hk ht h2
  have hy : (BitVec.ofNat 64 y).toNat = y := by rw [BitVec.toNat_ofNat]; omega
  unfold memNat
  rw [hkp b (hS b hb) _ (by rw [hy]; exact ⟨h1, by simp only [Hole.stop]; omega⟩)]

/-- **A sub-drop's precondition at a call**, on the vector at `x` whose blocks `B` (the entry's) lead the blocks to
free: its header kept and where `HdrAt` says, its lengths as at the entry. -/
theorem sub_pre {env : EnvH} (hae : env.alloc = AllocEnv.image) {k x : Nat} (hk : k = 3 ∨ k = 4) {own : List Hole}
    {h : LHeap} {lv B rest : List Hole} {regs : Reg → Word} (hat : AllocAt env.alloc M h lv)
    (hn : (B ++ rest).Nodup) (hin : ∀ c ∈ B ++ rest, c ∈ lv ∧ c ∈ own)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a) (hB : ovB k m x = B)
    (hok : ovOk k m x) (hh : AgH M m x) (h10 : (regs .x10).toNat = x) (hhdr : HdrAt lv B (regs .x2) x) :
    SubPre env k lv B h.list.hi regs M := by
  have hBl : ∀ c ∈ B, c ∈ lv := fun c hc => (hin c (List.mem_append_left _ hc)).1
  have hag : Ag M m (ovB k m x) := hB ▸ ag_of_kp hae hat hkp hBl
  have e := ovB_congr hk hh hok hag
  apply subPre_intro
  rw [h10, e, hB]
  exact ⟨⟨hhdr, ovOk_congr hk hh hok hag, (List.nodup_append.1 hn).1, fun _ h => h⟩,
    ⟨h, hat, hBl, le_refl _⟩, rfl⟩

/-- **After a sub-drop**: from the heap's state with the callee's blocks `B` leading the blocks to free, the callee's
post and frame, the heap's state without `B`, and every word the callee changed in the caller's write set at the
callee's stack top `sp` (`MayWriteH` over the caller's `live` and `own`). -/
theorem hs_sub {env : EnvH} {live own : List Hole} {m0 M' : MachineState} {h : LHeap} {lv B rest fin : List Hole}
    {τ : Nat} {sp : Word} (hat : AllocAt env.alloc M h lv)
    (hn : (B ++ rest).Nodup) (hin : ∀ c ∈ B ++ rest, c ∈ lv ∧ c ∈ own) (hd : lv.diff (B ++ rest) = fin)
    (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (hpost : HeapPost env.alloc lv B τ 0 (DropPost lv B) M')
    (hfr : FrameW (MayWriteH env.stackLimit env.alloc lv B sp fun _ => False) M M') :
    HS env live own m0 M' rest fin ∧
      ∀ a, M'.getMem a ≠ M.getMem a → MayWriteH env.stackLimit env.alloc live own sp (fun _ => False) a := by
  obtain ⟨h', lv', hat', -, rfl, hgone⟩ := hpost
  have hlv := canon_nodup hat.1.2.2.1
  have hBo : ∀ c ∈ B, c ∈ own := fun c hc => (hin c (List.mem_append_left _ hc)).2
  have hBl : ∀ c ∈ B, c ∈ lv := fun c hc => (hin c (List.mem_append_left _ hc)).1
  -- a block in use not in `B` is protected from the callee
  have hprot : ∀ c ∈ lv, c ∉ B → ∀ a : Word, c.Mem a.toNat → M'.getMem a = M.getMem a :=
    fun c hc hcB a ha =>
    hfr a fun hw => by
      have hb := hat.1.2.2.1.block c hc
      have e0 := hat.1.1
      have e1 := hat.1.2.1
      have hl := env.layout
      have ho := env.alloc_ok
      unfold AllocEnv.Ok at ho
      simp only [Hole.Mem, Hole.stop] at ha hb
      rcases hw with hw | hw | hw | ⟨-, -, hw⟩
      · omega
      · exact hw
      · omega
      · exact hw ⟨c, hc, hcB, ha⟩
  refine ⟨⟨h', _, hat', (List.nodup_append.1 hn).2.1, fun c hc => ?_, ?_, fun c hc hco => ?_,
    fun c hc a ha => ?_⟩, fun a ha => ?_⟩
  · have hcB : c ∉ B := fun hcB => (List.nodup_append.1 hn).2.2 c hcB c hc rfl
    have := hin c (List.mem_append_right _ hc)
    exact ⟨(hlv.mem_sdiff_iff).2 ⟨this.1, hcB⟩, this.2⟩
  · rw [← hd, List.diff_append]
  · have hcB : c ∉ B := fun h => hco (hBo c h)
    exact (hlv.mem_sdiff_iff).2 ⟨hlo c hc hco, hcB⟩
  · obtain ⟨hcl, hcB⟩ := (hlv.mem_sdiff_iff).1 hc
    rw [hprot c hcl hcB a ha]; exact hkp c hcl a ha
  · have hw : MayWriteH env.stackLimit env.alloc lv B sp (fun _ => False) a := by
      by_contra hw; exact ha (hfr a hw)
    rcases hw with hw | hw | hw | ⟨h1, h2, hw⟩
    · exact .inl hw
    · exact hw.elim
    · exact .inr (.inr (.inl hw))
    · refine .inr (.inr (.inr ⟨h1, h2, fun ⟨c, hc, hco, hm⟩ =>
        hw ⟨c, hlo c hc hco, fun h => hco (hBo c h), hm⟩⟩))

/-- **A sub-drop's precondition over the caller's heap state**: the blocks `B` of the vector at `a0` (the entry's,
`ovB k m0`) lead the blocks to free, its lengths as at the entry, its header read as at the entry, 8-aligned, on the
caller's stack or inside a block in use that outlives it (one of `rest`, or of `fin`). Irreducible. -/
@[irreducible] def SubPreH (env : EnvH) (k : Nat) (live own : List Hole) (m0 : MachineState) (B rest fin : List Hole)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  HS env live own m0 m (B ++ rest) fin ∧ ovB k m0 (regs .x10).toNat = B ∧ ovOk k m0 (regs .x10).toNat ∧
    AgH m m0 (regs .x10).toNat ∧ (regs .x10).toNat % 8 = 0 ∧
    (((regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
      ∃ b ∈ rest ++ fin, b.addr ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ b.stop)

theorem subPreH_intro {env : EnvH} {k : Nat} {live own : List Hole} {m0 : MachineState} {B rest fin : List Hole}
    {regs : Reg → Word} (h1 : HS env live own m0 M (B ++ rest) fin) (h2 : ovB k m0 (regs .x10).toNat = B)
    (h3 : ovOk k m0 (regs .x10).toNat) (h4 : AgH M m0 (regs .x10).toNat) (h5 : (regs .x10).toNat % 8 = 0)
    (h6 : ((regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
      ∃ b ∈ rest ++ fin, b.addr ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ b.stop) :
    SubPreH env k live own m0 B rest fin regs M := by
  unfold SubPreH; exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **A sub-drop's contract over the caller's heap state**: from `SubPreH`, the heap's state without `B`, writing
only the caller's write set at the callee's stack top. -/
theorem sub_contractH {env : EnvH} {p : Lprog (Op Reg) Reg} {f k need : Nat} (hae : env.alloc = AllocEnv.image)
    (hk : k = 3 ∨ k = 4) (hV : DropSpecG env p f k need) (live own : List Hole) (m0 : MachineState)
    (B rest fin : List Hole) :
    HoldsTH env p f need (SubPreH env k live own m0 B rest fin) (fun _ _ _ m' => HS env live own m0 m' rest fin)
      (fun regs _ => MayWriteH env.stackLimit env.alloc live own (regs .x2) fun _ => False) := by
  refine HoldsTH.of_forall_frame (X := LHeap × List Hole)
    (fun x => sub_contract hV x.2 B x.1.list.hi) fun _ regs m _ hP => ?_
  unfold SubPreH at hP
  obtain ⟨⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩, hB, hok, hh, h8, hhd⟩ := hP
  have hlv := canon_nodup hat.1.2.2.1
  refine ⟨(h, lv), sub_pre hae hk hat hn hin hkp hB hok hh rfl ⟨h8, ?_⟩, fun r' m' hfr hpo => ?_,
    fun _ _ h => h.elim⟩
  · rcases hhd with hs | ⟨b, hb, h1, h2⟩
    · exact .inl hs
    · refine .inr ⟨b, ?_, ?_, h1, h2⟩
      · rcases List.mem_append.1 hb with hb | hb
        · exact (hin b (List.mem_append_right _ hb)).1
        · rw [← hd] at hb; exact List.diff_subset _ _ hb
      · intro hbB
        rcases List.mem_append.1 hb with hb | hb
        · exact (List.nodup_append.1 hn).2.2 b hbB b hb rfl
        · rw [← hd] at hb
          exact ((hlv.mem_sdiff_iff).1 hb).2 (List.mem_append_left _ hbB)
  · obtain ⟨hHS, hw⟩ := hs_sub hat hn hin hd hlo hkp hpo hfr
    exact ⟨hHS, fun a ha => by_contra fun hne => ha (hw a hne)⟩

end Rv64mc.ProofF.Drop.VecVecForm
