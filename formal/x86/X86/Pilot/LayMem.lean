module

public import X86.Pilot.LayKit
public import X86.Cfg.Tac2

/-!
# `AdditiveNttF64::layers`: what the steps keep, the chunks' values

`Mem` through writes in the stack (`Mem.frame`, `Mem.walk`), the pairs and the runs through them (`VecAt.frame`,
`RunsAt.frame`), the runs from one chunk to the next (`runs_next`, `runs_done`), the pairs' count (`P_len`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

/-- The offsets of the words every point keeps. -/
def memOffs : List Nat := [56, 64, 72, 104, 112, 120, 128, 136, 144, 152, 160]

/-! ## The chunks -/

theorem colF_nil (c : Nat → BitVec 64) : colF [] c = c := rfl

/-- A chunk's pairs done: the next chunk's start. -/
theorem val_next (P : List Pair) (v : Nat → Nat → BitVec 64) {L c k w : Nat} (hw : w < L) :
    val P v L c P.length k w = val P v L (c + 1) 0 k w := by
  unfold val
  rw [List.take_length, List.take_zero, colF_nil]
  by_cases h1 : w < 128 * c
  · simp only [h1, ↓reduceIte, show w < 128 * (c + 1) by omega]
  · by_cases h2 : w < min (128 * c + 128) L
    · simp only [h1, h2, ↓reduceIte, show w < 128 * (c + 1) by omega]
    · simp only [h1, h2, ↓reduceIte, show ¬w < 128 * (c + 1) by omega, ite_self]

/-- The last chunk's pairs done: the model's words. -/
theorem val_done (P : List Pair) (v : Nat → Nat → BitVec 64) {L c k w : Nat} (hw : w < L)
    (hc : L ≤ 128 * c + 128) : val P v L c P.length k w = colF P (fun k' => v k' w) k := by
  unfold val
  rw [List.take_length]
  by_cases h1 : w < 128 * c
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte, show w < min (128 * c + 128) L by omega]

theorem P_len (m : MachineData) : (P m).length ≤ capOf m := preP_len _ _ _ _ _

theorem cap_lt {m : MachineData} (h : gOf m < 32) : capOf m < 2 ^ 37 := by
  unfold capOf
  have h1 : 2 ^ gOf m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : gOf m * 2 ^ gOf m ≤ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) h1
  omega

theorem runs_next {m : MachineData} {d : DataMem} {c : Nat} (h : RunsAt m d c (P m).length) : RunsAt m d (c + 1) 0 :=
  fun k hk w hw => (h k hk w hw).trans (val_next _ _ hw)

theorem runs_done {m : MachineData} {d : DataMem} {c : Nat} (h : RunsAt m d c (P m).length) (hc : c + 1 = ncOf m) :
    ∀ k < nOf m, ∀ w < LOf m, word d (rp m k + BitVec.ofNat 64 (8 * w)) = outW m k w :=
  fun k hk w hw => (h k hk w hw).trans (val_done _ _ hw (by unfold ncOf at hc; omega))

/-! ## The butterfly loops' words -/

theorem bw8 {m : MachineData} {pb : BitVec 64} {d : DataMem} (h : WordsAt d (B m) (bw m pb)) :
    word d (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (P m).length :=
  h (8, BitVec.ofNat 64 (P m).length) (List.Mem.head _)

theorem bw16 {m : MachineData} {pb : BitVec 64} {d : DataMem} (h : WordsAt d (B m) (bw m pb)) :
    word d (B m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (LOf m) := h (16, BitVec.ofNat 64 (LOf m)) (.tail _ (.head _))

theorem bw24 {m : MachineData} {pb : BitVec 64} {d : DataMem} (h : WordsAt d (B m) (bw m pb)) :
    word d (B m + BitVec.ofNat 64 24) = pb := h (24, pb) (.tail _ (.tail _ (.head _)))

theorem bw48 {m : MachineData} {pb : BitVec 64} {d : DataMem} (h : WordsAt d (B m) (bw m pb)) :
    word d (B m + BitVec.ofNat 64 48) = pb + BitVec.ofNat 64 (24 * (P m).length) :=
  h (48, pb + BitVec.ofNat 64 (24 * (P m).length))
    (.tail _ (.tail _ (.tail _ (.head _))))

theorem bw_off {m : MachineData} {pb : BitVec 64} {N lo n : Nat}
    (h : wordsOff [(8, (0 : BitVec 64)), (16, 0), (24, 0), (48, 0)] N lo n = true) : wordsOff (bw m pb) N lo n = true :=
  h

/-! ## Every point's words -/

section
variable {m : MachineData} {pb : BitVec 64} {d : DataMem}
  (h : WordsAt d (B m) [(56, reg m .rdx), (64, BitVec.ofNat 64 (capOf m)), (72, pb), (104, selfOf m)])
include h

theorem vec56 : word d (B m + BitVec.ofNat 64 56) = reg m .rdx := h (56, reg m .rdx) (.head _)
theorem vec64 : word d (B m + BitVec.ofNat 64 64) = BitVec.ofNat 64 (capOf m) :=
  h (64, BitVec.ofNat 64 (capOf m)) (.tail _ (.head _))
theorem vec72 : word d (B m + BitVec.ofNat 64 72) = pb := h (72, pb) (.tail _ (.tail _ (.head _)))
theorem vec104 : word d (B m + BitVec.ofNat 64 104) = selfOf m :=
  h (104, selfOf m) (.tail _ (.tail _ (.tail _ (.head _))))

end

theorem ws160 {m : MachineData} {d : DataMem} (h : WordsAt d (B m) (ws m)) :
    word d (B m + BitVec.ofNat 64 160) = word m.dmem (rspOf m) :=
  h (160, word m.dmem (rspOf m)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

/-- The caller's saves, popped at the exit. -/
theorem ws_pops {m : MachineData} {d : DataMem} (h : WordsAt d (B m) (ws m)) :
    ∀ p ∈ pops, p.2 + 8 ≤ 168 ∧ word d (B m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, h (112, m.regs.get64 .rbx) (.head _)⟩
  · exact ⟨by decide, h (120, m.regs.get64 .r12) (.tail _ (.head _))⟩
  · exact ⟨by decide, h (128, m.regs.get64 .r13) (.tail _ (.tail _ (.head _)))⟩
  · exact ⟨by decide, h (136, m.regs.get64 .r14) (.tail _ (.tail _ (.tail _ (.head _))))⟩
  · exact ⟨by decide, h (144, m.regs.get64 .r15) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  · exact ⟨by decide, h (152, m.regs.get64 .rbp) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩

/-- A byte of a fresh block is no byte of a range that was data memory. -/
theorem fresh_notIn [AllocModel] {d0 d : DataMem} {q : BitVec 64} {n : Nat} (hF : Fresh d0 d q n) {b : BitVec 64}
    {L : Nat} (hm : Mapped d0 b L) {i : Nat} (hi : i < n) : ¬InRange b L (q + BitVec.ofNat 64 i) := fun h => by
  have h1 := hm _ h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, hF.2.1 i hi] at h1
  exact absurd h1 (by decide)

theorem inR_le {a x : BitVec 64} {n N : Nat} (h : InRange a n x) (hle : n ≤ N) : InRange a N x := by
  unfold InRange at h ⊢
  omega

theorem ws_mem {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : p.1 ∈ memOffs := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [memOffs]

theorem vec_mem {m : MachineData} {pb : BitVec 64} {p : Nat × BitVec 64}
    (hp : p ∈ [(56, reg m .rdx), (64, BitVec.ofNat 64 (capOf m)), (72, pb), (104, selfOf m)]) : p.1 ∈ memOffs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [memOffs]

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem VBlk.congr {m d d' : MachineData} {pb : BitVec 64} (h : VBlk m pb d)
    (hl : ∀ q, live d'.dmem q = live d.dmem q) (hk : Kept d.dmem d'.dmem) : VBlk m pb d' := by
  obtain ⟨z, nz⟩ := h
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · obtain ⟨e, hq⟩ := z hg
    exact ⟨e, fun q => (hl q).trans (hq q)⟩
  · obtain ⟨n0, ⟨f1, f2, f3, f4⟩, hlv, hq⟩ := nz hg
    exact ⟨n0, ⟨f1, f2, f3.of_kept hk, f4⟩, (hl pb).trans hlv, fun q hne => (hl q).trans (hq q hne)⟩

/-- **`Mem` through writes in the stack** that miss its words. -/
theorem Mem.frame {m d d' : MachineData} {pb : BitVec 64} (h : Pre m) (hM : Mem m pb d) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → InRange (W m) (stack + 192) q)
    (hw : ∀ o ∈ memOffs, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : Mem m pb d' :=
  ⟨hM.blk.congr (live_W h hf hX) hk,
    (hM.f.trans hf).mono fun q hq => hq.elim id fun hx => .inr (.inr (.inl (hX q hx))),
    hM.cf.keep hf (fun p hp => hw p.1 (ws_mem hp)) hdf hk, hM.vec.keep hf fun p hp => hw p.1 (vec_mem hp)⟩

/-- A walk's writes in frame bytes `[lo, hi)`. -/
theorem walk_fr {m d d' : MachineData} {ret : BitVec 64} (h : Pre m) {rest : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine d ((B m, 168) :: rest) (fun _ => 0) ret) S d')
    (hwf : (Env.ofMachine d ((B m, 168) :: rest) (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) {lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ 160)
    (hlim : lim.all (fun p => p.1 == 0 && decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true) :
    SameOutside d.dmem d'.dmem (InRange (B m + BitVec.ofNat 64 lo) (hi - lo)) :=
  (fr_frame h hm hwf hw hl hh hlim).1

/-- **`Mem` through a walk** writing frame bytes `[lo, hi)` that miss its words. -/
theorem Mem.walk {m d d' : MachineData} {pb ret : BitVec 64} (h : Pre m) (hM : Mem m pb d)
    {rest : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine d ((B m, 168) :: rest) (fun _ => 0) ret) S d')
    (hwf : (Env.ofMachine d ((B m, 168) :: rest) (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) {lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ 160)
    (hlim : lim.all (fun p => p.1 == 0 && decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true)
    (hav : wordsOff (memOffs.map fun o => (o, (0 : BitVec 64))) 168 lo (hi - lo) = true) : Mem m pb d' := by
  have hw' := words_off (B := B m) h.frame.2.1 hav (by omega)
  exact hM.frame h (walk_fr h hm hwf hw hl hh hlim) (fun q hq => inW h hl hh hq)
    (fun o ho i hi => hw' (o, 0) (List.mem_map.mpr ⟨o, ho, rfl⟩) i hi) (hm.kept hwf) hm.df

/-- The pairs through writes in the stack. -/
theorem VecAt.frame {m d d' : MachineData} {pb : BitVec 64} {ps : List Pair} (h : Pre m) (hb : VBlk m pb d)
    (hv : VecAt d.dmem pb ps) (hlen : ps.length ≤ capOf m) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → InRange (W m) (stack + 192) q) : VecAt d'.dmem pb ps := by
  intro q hq
  have hg : gOf m ≠ 0 := fun hg => by
    unfold capOf at hlen
    rw [hg, Nat.zero_mul] at hlen
    omega
  obtain ⟨-, hF, -, -⟩ := hb.nz hg
  have key : ∀ o, o + 8 ≤ 24 → word d'.dmem (pb + BitVec.ofNat 64 (24 * q + o)) =
      word d.dmem (pb + BitVec.ofNat 64 (24 * q + o)) := fun o ho => hf.word fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact fresh_notIn hF h.stk.wMap (show 24 * q + o + i < 24 * capOf m by omega) (inR_le (hX _ hx) (by omega))
  have k0 := key 0 (by decide)
  rw [Nat.add_zero] at k0
  obtain ⟨e0, e1, e2⟩ := hv q hq
  exact ⟨k0.trans e0, (key 8 (by decide)).trans e1, (key 16 (by decide)).trans e2⟩

/-- The runs through writes in the stack. -/
theorem RunsAt.frame {m : MachineData} {d d' : DataMem} {c p : Nat} (h : Pre m) (hr : RunsAt m d c p)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange (W m) (stack + 192) q) :
    RunsAt m d' c p := fun k hk w hw => by
  refine (hf.word fun i hi hx => ?_).trans (hr k hk w hw)
  have r := h.runs k hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  exact not_inRange_of_apart (r.w.mono (Nat.le_refl _) (by omega)) r.nw (h.stk.wNw.mono (by omega)) (by omega)
    (hX _ hx)

omit [XHostV] in
/-- The bytes the pair loops keep through writes in the stack. -/
theorem pf_frame {m : MachineData} {d d' : DataMem} (hp : SameOutside m.dmem d (Fr m)) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange (W m) (stack + 192) q) : SameOutside m.dmem d' (Fr m) :=
  (hp.trans hf).mono fun q hq => hq.elim id fun hx => .inr (.inl (hX q hx))

end

end

end X86.Pilot.Lay
