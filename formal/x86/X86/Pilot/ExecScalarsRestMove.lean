module

public import X86.Pilot.ExecScalarsLoop
public import X86.Pilot.ExecScalarsLiveKit

/-!
# `cpu::execute::execute_scalars`: headers moved, the `Execution` kept

A vector's, the pages' and the trace's header read at `v'` in `d'` with the words of `v` in `d` (`HdrMv`), their
blocks' bytes and registry entries the same, decode the same (`vecAt_move`, `pagesAt_move`, `cell_move`, `trOf_move`):
the result's headers are the frame's, copied. `execAt_keep`: the `Execution` through a change keeping the result's
bytes and its blocks (their bytes and registry entries).
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ExecPages X86.Pilot.ExecScalarsModel
open X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsLiveKit

@[expose] public section

/-- The aligned words of the `n` bytes at `v'` in `d'` those at `v` in `d`. -/
def HdrMv (d d' : DataMem) (v v' : BitVec 64) (n : Nat) : Prop :=
  ∀ i, 8 * i + 8 ≤ n → word d' (at' v' (8 * i)) = word d (at' v (8 * i))

section
variable {d d' : DataMem} {v v' : BitVec 64} {n : Nat}

theorem HdrMv.of_agree (h : Agree d d' v n) : HdrMv d d' v v n := fun _ ho => Agree.at h ho

theorem HdrMv.sub (h : HdrMv d d' v v' n) {j k : Nat} (hk : 8 * j + k ≤ n) :
    HdrMv d d' (at' v (8 * j)) (at' v' (8 * j)) k :=
  fun p hp => by rw [at_add, at_add, ← Nat.mul_add]; exact h _ (by omega)

theorem HdrMv.cap (h : HdrMv d d' v v' n) (hn : 8 ≤ n) : capAt d' v' = capAt d v := by
  have e := h 0 hn
  rw [Nat.mul_zero, at0, at0] at e
  unfold capAt
  rw [e]

theorem HdrMv.ptr (h : HdrMv d d' v v' n) (hn : 16 ≤ n) : ptrAt d' v' = ptrAt d v := h 1 hn

theorem HdrMv.len (h : HdrMv d d' v v' n) (hn : 24 ≤ n) : lenAt d' v' = lenAt d v := by
  unfold lenAt
  rw [show word d' (v' + BitVec.ofNat 64 16) = word d (v + BitVec.ofNat 64 16) from h 2 hn]

end

variable [AllocModel]

/-- **A vector moved.** -/
theorem vecAt_move {d d' : DataMem} {v v' : BitVec 64} {e : Nat} (h : VecAt d v e) (hw : HdrMv d d' v v' 24)
    (hb : capAt d v ≠ 0 → Agree d d' (ptrAt d v) (capAt d v * e))
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (ha : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * e) v' 24) : VecAt d' v' e := by
  have hc := hw.cap (by decide)
  have hp := hw.ptr (by decide)
  have hn := hw.len (by decide)
  refine ⟨by rw [hn, hc]; exact h.le, by rw [hc]; exact h.capOk, fun h0 => ?_⟩
  rw [hc] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := h.own h0
  exact ⟨o1, by rw [hl h0]; exact o2, Agree.mapped (hb h0) o3, o4, o5, ha h0⟩

/-- **The pages moved**, their array's and pages' bytes and entries kept, apart from the new header. -/
theorem pagesAt_move {d d' : DataMem} {M M' : BitVec 64} (h : PagesAt d M) (hw : HdrMv d d' M M' 24)
    (harr : Agree d d' (ptrAt d M) (capAt d M * 24))
    (hla : capAt d M ≠ 0 → live d' (ptrAt d M) = live d (ptrAt d M))
    (hpg : ∀ j < lenAt d M, Agree d d' (pptr d M j) 1572864 ∧ live d' (pptr d M j) = live d (pptr d M j))
    (hA : capAt d M ≠ 0 → Apart (ptrAt d M) (capAt d M * 24) M' 144)
    (hP : ∀ j < lenAt d M, Apart (pptr d M j) 1572864 M' 144) :
    PagesAt d' M' ∧ lenAt d' M' = lenAt d M ∧ ∀ j < lenAt d M, pptr d' M' j = pptr d M j := by
  have hc := hw.cap (by decide)
  have hp := hw.ptr (by decide)
  have hn := hw.len (by decide)
  have hle := h.vec.le
  have hpp : ∀ j < lenAt d M, pptr d' M' j = pptr d M j := fun j hj => by
    unfold pptr
    rw [hp]
    exact Agree.atR harr (o := 24 * j + 8) (by omega)
  refine ⟨⟨vecAt_move h.vec hw (fun _ => harr) hla fun h0 => ?_, by rw [hc]; exact h.cap,
    by rw [hn]; exact h.len, fun j hj => ?_, fun j hj => ?_, fun i j hi hj hij => ?_, fun h0 => ?_⟩, hn, hpp⟩
  · have := hA h0
    unfold Apart at this ⊢
    omega
  · rw [hn] at hj
    rw [hp, Agree.atR harr (o := 24 * j) (by omega), Agree.atR harr (o := 24 * j + 16) (by omega)]
    exact h.desc j hj
  · rw [hn] at hj
    rw [hpp j hj, hp, hc]
    obtain ⟨o1, o2, o3, o4, o5, -, o7⟩ := h.own j hj
    exact ⟨o1, by rw [(hpg j hj).2]; exact o2, Agree.mapped (hpg j hj).1 o3, o4, o5, hP j hj, o7⟩
  · rw [hn] at hi hj
    rw [hpp i hi, hpp j hj]
    exact h.pp i j hi hj hij
  · rw [hc] at h0 ⊢
    rw [hp]
    exact hA h0

omit [AllocModel] in
/-- **A cell through moved pages.** -/
theorem cell_move {d d' : DataMem} {M M' : BitVec 64} (hlen : lenAt d' M' = lenAt d M)
    (hpp : ∀ j < lenAt d M, pptr d' M' j = pptr d M j)
    (hpg : ∀ j < lenAt d M, Agree d d' (pptr d M j) 1572864) (c : Nat) :
    (if c / 65536 < lenAt d' M' then cellOf d' (cellAddr d' M' c) else .unw) =
      (if c / 65536 < lenAt d M then cellOf d (cellAddr d M c) else .unw) := by
  rw [hlen]
  by_cases hc : c / 65536 < lenAt d M
  · simp only [hc, ↓reduceIte]
    have e : cellAddr d' M' c = cellAddr d M c := by unfold cellAddr; rw [hpp _ hc]
    rw [e]
    exact cellOf_congr (Agree.sub (hpg _ hc) (o := 24 * (c % 65536)) (k := 24) (by omega))
  · simp only [hc, ↓reduceIte]

omit [AllocModel] in
/-- **The trace moved**, its rows' and counts' bytes kept. -/
theorem trOf_move {d d' : DataMem} {T T' : BitVec 64} (hw : HdrMv d d' T T' 168)
    (hr : ∀ t < 6, Agree d d' (ptrAt d (at' T (24 * t))) (4 * lenAt d (at' T (24 * t))))
    (hb : Agree d d' (ptrAt d (at' T 144)) (4 * lenAt d (at' T 144))) : trOf d' T' = trOf d T := by
  have hp : ∀ j, 8 * j + 24 ≤ 168 → ptrAt d' (at' T' (8 * j)) = ptrAt d (at' T (8 * j)) := fun j hx =>
    (hw.sub hx).ptr (by decide)
  have hn : ∀ j, 8 * j + 24 ≤ 168 → lenAt d' (at' T' (8 * j)) = lenAt d (at' T (8 * j)) := fun j hx =>
    (hw.sub hx).len (by decide)
  unfold trOf
  rw [hp 18 (by decide), hn 18 (by decide)]
  congr 1
  · funext t
    by_cases ht : t < 6
    · simp only [ht, ↓reduceIte]
      rw [show 24 * t = 8 * (3 * t) by omega, hp (3 * t) (by omega), hn (3 * t) (by omega), ← show 24 * t = 8 * (3 * t)
        by omega, u32s_congr (hr t ht)]
    · simp only [ht, ↓reduceIte]
  · funext i
    by_cases hi : i < lenAt d (at' T 144)
    · simp only [hi, ↓reduceIte, Agree.u4 hb (o := 4 * i) (by omega)]
    · simp only [hi, ↓reduceIte]

/-- A vector's elements inside its block. -/
theorem agree_elems {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hb : Agree d d' (vblk d v e).1 (vblk
  d v e).2) :
    Agree d d' (ptrAt d v) (e * lenAt d v) := agree_mono hb (vec_part h)

omit [AllocModel] in
theorem vblk_agree {d d' : DataMem} {v : BitVec 64} {e : Nat} (hb : Agree d d' (vblk d v e).1 (vblk d v e).2) :
    Agree d d' (ptrAt d v) (capAt d v * e) := by
  have e1 : (vblk d v e).2 = capAt d v * e := by show blkAt d v e = _; unfold blkAt; split <;> simp_all
  rw [e1] at hb
  exact hb

section
variable {S : Sem} {C : Ctx} {s : StW S.G} {d d' : DataMem} {o : BitVec 64}

omit [AllocModel] in
theorem out_arr : vblk d o 24 ∈ outBlocks d o := by simp [outBlocks]

omit [AllocModel] in
theorem out_page {j : Nat} (hj : j < lenAt d o) : (pptr d o j, 1572864) ∈ outBlocks d o := by
  simp only [outBlocks, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
  exact .inl (.inl (.inr ⟨j, hj, rfl⟩))

omit [AllocModel] in
theorem out_unread : vblk d (at' o 32) 4 ∈ outBlocks d o := by simp [outBlocks]

omit [AllocModel] in
theorem out_row {t : Nat} (ht : t < 6) : vblk d (at' o (56 + 24 * t)) 4 ∈ outBlocks d o := by
  simp only [outBlocks, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
  exact .inl (.inr (.inr ⟨t, ht, rfl⟩))

omit [AllocModel] in
theorem out_bc : vblk d (at' o 200) 4 ∈ outBlocks d o := by simp [outBlocks]

/-- **The `Execution` kept** through a change keeping the result's bytes and its blocks. -/
theorem execAt_keep (h : ExecAt C s d o) (ho : Agree d d' o 248)
    (hb : ∀ b ∈ outBlocks d o, Agree d d' b.1 b.2 ∧ (b.2 ≠ 0 → live d' b.1 = live d b.1)) : ExecAt C s d' o := by
  have hl0 : ∀ {v : BitVec 64} {e : Nat}, 0 < e → vblk d v e ∈ outBlocks d o → capAt d v ≠ 0 →
      live d' (ptrAt d v) = live d (ptrAt d v) := fun he hm h0 => (hb _ hm).2 (by
    show blkAt _ _ _ ≠ 0
    unfold blkAt
    simp only [h0, ↓reduceIte]
    exact Nat.mul_ne_zero h0 (by omega))
  have vk : ∀ {x e : Nat}, x + 24 ≤ 248 → 0 < e → VecAt d (at' o x) e → vblk d (at' o x) e ∈ outBlocks d o →
      VecAt d' (at' o x) e := fun hx he hv hm =>
    vecAt_move hv (HdrMv.of_agree (Agree.sub ho hx)) (fun _ => vblk_agree (hb _ hm).1) (hl0 he hm)
      fun h0 => (hv.own h0).2.2.2.2.2
  obtain ⟨pg, hlen, hpp⟩ := pagesAt_move h.pages (HdrMv.of_agree (agree_mono ho (by decide)))
    (vblk_agree (hb _ out_arr).1) (fun h0 => hl0 (by decide) out_arr h0)
    (fun j hj => ⟨(hb _ (out_page hj)).1, (hb _ (out_page hj)).2 (Nat.succ_ne_zero _)⟩) h.pages.am
    fun j hj => (h.pages.own j hj).2.2.2.2.2.1
  have hu := h.unreadV
  have hU : VecAt d' (at' o 32) 4 := vk (by decide) (by decide) hu out_unread
  have hUp := (HdrMv.of_agree (Agree.sub ho (o := 32) (k := 24) (by decide))).ptr (by decide)
  have hUl := (HdrMv.of_agree (Agree.sub ho (o := 32) (k := 24) (by decide))).len (by decide)
  refine ⟨by rw [Agree.wd ho (by decide)]; exact h.ok, pg, fun c => by
    rw [cell_move hlen hpp fun j hj => (hb _ (out_page hj)).1]; exact h.cells c,
    by rw [Agree.at ho (by decide)]; exact h.len, hU, ?_, fun t ht => vk (by omega) (by decide) (h.rowsV t ht)
      (out_row ht), vk (by decide) (by decide) h.bcV out_bc, ?_, by rw [Agree.at ho (by decide)]; exact h.counts,
    by rw [Agree.at ho (by decide)]; exact h.cycles, by rw [Agree.at ho (by decide)]; exact h.used⟩
  · rw [hUp, hUl, u32s_congr (agree_elems hu (hb _ out_unread).1)]
    exact h.unread
  · rw [trOf_move (T' := at' o 56) (HdrMv.of_agree (Agree.sub ho (o := 56) (k := 168) (by decide)))
      (fun t ht => by
        have hv := h.rowsV t ht
        rw [at_add]
        exact agree_elems hv (hb _ (out_row ht)).1)
      (by
        rw [at_add]
        exact agree_elems h.bcV (hb _ out_bc).1)]
    exact h.trace

end

end

end X86.Pilot.ExecScalarsRest
