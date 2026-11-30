module

public import X86.Pilot.ExecScalarsDec

/-!
# `cpu::execute::execute_scalars`: the decoders read only their footprint

`Agree d d' a n`: the `n` bytes from `a` the same in both. The memory's decoder reads its header (144 bytes), the
page array's first `24 * len` bytes, the pages, the links' table (`24` bytes a slot, below its size) and the first
`len` elements of `chains`, `edges` and `unwritten_reads` (`MemFoot`); the advice's its header and `next`'s first
`8 * len` bytes; the trace's its seven headers and their elements. A walk or a callee that writes elsewhere keeps the
decoded state (`memOf_congr`, `advOf_congr`, `trOf_congr`).
-/

namespace X86.Pilot.ExecScalarsCongr

open X86 X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec

@[expose] public section

/-- The `n` bytes from `a` agree. -/
def Agree (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

variable {d d' : DataMem}

theorem Agree.sub {a : BitVec 64} {n : Nat} (h : Agree d d' a n) {o k : Nat} (hk : o + k ≤ n) :
    Agree d d' (at' a o) k := fun i hi => by
  unfold at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem Agree.wd {a : BitVec 64} {n : Nat} (h : Agree d d' a n) (hn : 8 ≤ n) : X86.word d' a = X86.word d a :=
  word_congr fun i hi => h i (by omega)

theorem Agree.wdN {a : BitVec 64} {n k : Nat} (h : Agree d d' a n) (hn : k ≤ n) :
    X86.wordN d' a k = X86.wordN d a k :=
  wordN_congr fun i hi => h i (by omega)

theorem Agree.at {a : BitVec 64} {n o : Nat} (h : Agree d d' a n) (ho : o + 8 ≤ n) :
    X86.word d' (at' a o) = X86.word d (at' a o) :=
  Agree.wd (Agree.sub h ho) (Nat.le_refl 8)

theorem Agree.atR {a : BitVec 64} {n o : Nat} (h : Agree d d' a n) (ho : o + 8 ≤ n) :
    X86.word d' (a + BitVec.ofNat 64 o) = X86.word d (a + BitVec.ofNat 64 o) := Agree.at h ho

theorem Agree.w4R {a : BitVec 64} {n o : Nat} (h : Agree d d' a n) (ho : o + 4 ≤ n) :
    X86.wordN d' (a + BitVec.ofNat 64 o) 4 = X86.wordN d (a + BitVec.ofNat 64 o) 4 :=
  Agree.wdN (Agree.sub h ho) (Nat.le_refl 4)

theorem Agree.u4 {a : BitVec 64} {n o : Nat} (h : Agree d d' a n) (ho : o + 4 ≤ n) :
    ExecScalarsDec.u32 d' (at' a o) = ExecScalarsDec.u32 d (at' a o) := by
  unfold ExecScalarsDec.u32
  rw [Agree.wdN (Agree.sub h ho) (Nat.le_refl 4)]

theorem cellOf_congr {a : BitVec 64} (h : Agree d d' a 24) : cellOf d' a = cellOf d a := by
  unfold cellOf
  rw [Agree.wd h (by decide), Agree.at h (o := 8) (by decide), Agree.u4 h (o := 16) (by decide),
    Agree.wdN (Agree.sub h (o := 20) (k := 1) (by decide)) (Nat.le_refl 1)]

theorem pairAt_congr {p : BitVec 64} {n : Nat} (h : Agree d d' p (8 * n)) (i : Nat) :
    pairAt d' p n i = pairAt d p n i := by
  unfold pairAt
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte, Agree.u4 h (o := 8 * i) (by omega), Agree.u4 h (o := 8 * i + 4) (by omega)]
  · simp only [hi, ↓reduceIte]

theorem u32s_congr {p : BitVec 64} {n : Nat} (h : Agree d d' p (4 * n)) : u32s d' p n = u32s d p n := by
  unfold u32s
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  exact Agree.u4 h (by omega)

/-- What the memory's decoder reads. -/
structure MemFoot (d d' : DataMem) (M : BitVec 64) : Prop where
  hdr : Agree d d' M 144
  arr : Agree d d' (ptrAt d M) (24 * lenAt d M)
  pages : ∀ j < lenAt d M, Agree d d' (pptr d M j) 1572864
  links : Agree d d' (GPowX.mP d (at' M 24)) (24 * GPowX.mN d (at' M 24))
  chains : Agree d d' (ptrAt d (at' M 56)) (8 * lenAt d (at' M 56))
  edges : Agree d d' (ptrAt d (at' M 80)) (8 * lenAt d (at' M 80))
  unread : Agree d d' (ptrAt d (at' M 104)) (4 * lenAt d (at' M 104))

theorem hdr_word {M : BitVec 64} (h : Agree d d' M 144) {o : Nat} (ho : o + 8 ≤ 144) :
    X86.word d' (at' M o) = X86.word d (at' M o) := Agree.at h ho

theorem at_add (M : BitVec 64) (o p : Nat) : at' (at' M o) p = at' M (o + p) := by
  unfold at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptr_eq {M : BitVec 64} {n : Nat} (h : Agree d d' M n) {o : Nat} (ho : o + 24 ≤ n) :
    ptrAt d' (at' M o) = ptrAt d (at' M o) := by
  unfold ptrAt
  rw [show (at' M o) + BitVec.ofNat 64 8 = at' M (o + 8) from at_add M o 8]
  exact Agree.at h (by omega)

theorem len_eq {M : BitVec 64} {n : Nat} (h : Agree d d' M n) {o : Nat} (ho : o + 24 ≤ n) :
    lenAt d' (at' M o) = lenAt d (at' M o) := by
  unfold lenAt
  rw [show (at' M o) + BitVec.ofNat 64 16 = at' M (o + 16) from at_add M o 16]
  rw [Agree.at h (by omega)]

theorem at0 (M : BitVec 64) : at' M 0 = M := by simp [at']

theorem mapOf_congr {h : BitVec 64} (hh : Agree d d' h 32) (ht : Agree d d' (GPowX.mP d h) (24 * GPowX.mN d h)) :
    mapOf d' h = mapOf d h := by
  have e8 : GPowX.mP d' h = GPowX.mP d h := by
    unfold GPowX.mP
    exact Agree.wd (Agree.sub hh (o := 8) (k := 8) (by decide)) (Nat.le_refl 8)
  have e16 : GPowX.mN d' h = GPowX.mN d h := by
    unfold GPowX.mN
    rw [Agree.atR hh (o := 16) (by decide)]
  have e24 : GPowX.mL d' h = GPowX.mL d h := by
    unfold GPowX.mL
    rw [Agree.atR hh (o := 24) (by decide)]
  unfold mapOf
  rw [e8, e16, e24]
  congr 1
  funext j
  by_cases hj : j < GPowX.mN d h
  · simp only [hj, ↓reduceIte]
    unfold GetOrInsert.view GetOrInsert.tagAt
    rw [Agree.atR ht (o := 24 * j) (by omega), Agree.atR ht (o := 24 * j + 8) (by omega),
      Agree.w4R ht (o := 24 * j + 16) (by omega)]
  · simp only [hj, ↓reduceIte]

/-- **The memory's decoder** reads only its footprint. -/
theorem memOf_congr {M : BitVec 64} (hf : MemFoot d d' M) : memOf d' M = memOf d M := by
  have hl : lenAt d' M = lenAt d M := by unfold lenAt; rw [Agree.atR hf.hdr (o := 16) (by decide)]
  have hp : ptrAt d' M = ptrAt d M := Agree.atR hf.hdr (o := 8) (by decide)
  have hpp : ∀ j < lenAt d M, pptr d' M j = pptr d M j := fun j hj => by
    unfold pptr
    rw [hp]
    exact Agree.atR hf.arr (o := 24 * j + 8) (by omega)
  have hu : usedAt d' M = usedAt d M := by unfold usedAt; rw [Agree.atR hf.hdr (o := 128) (by decide)]
  have hc : ExecScalarsDec.u32 d' (at' M 136) = ExecScalarsDec.u32 d (at' M 136) := Agree.u4 hf.hdr (by decide)
  have hk := mapOf_congr (Agree.sub hf.hdr (o := 24) (k := 32) (by decide)) hf.links
  have p56 := ptr_eq hf.hdr (o := 56) (by decide)
  have l56 := len_eq hf.hdr (o := 56) (by decide)
  have p80 := ptr_eq hf.hdr (o := 80) (by decide)
  have l80 := len_eq hf.hdr (o := 80) (by decide)
  have p104 := ptr_eq hf.hdr (o := 104) (by decide)
  have l104 := len_eq hf.hdr (o := 104) (by decide)
  unfold memOf
  rw [hl, hu, hc, hk, p56, l56, p80, l80, p104, l104, u32s_congr hf.unread]
  congr 1
  · funext c
    by_cases hj : c / 65536 < lenAt d M
    · simp only [hj, ↓reduceIte]
      unfold cellAddr
      rw [hpp _ hj]
      exact cellOf_congr (Agree.sub (hf.pages _ hj) (o := 24 * (c % 65536)) (k := 24) (by omega))
    · simp only [hj, ↓reduceIte]
  · funext i
    exact pairAt_congr hf.chains i
  · funext i
    exact pairAt_congr hf.edges i

/-- **The advice's decoder** reads its header and `next`'s elements. -/
theorem advOf_congr {A : BitVec 64} (hh : Agree d d' A 48) (hn : Agree d d' (ptrAt d A) (8 * lenAt d A)) :
    advOf d' A = advOf d A := by
  have hl : lenAt d' A = lenAt d A := by unfold lenAt; rw [Agree.atR hh (o := 16) (by decide)]
  have hp : ptrAt d' A = ptrAt d A := Agree.atR hh (o := 8) (by decide)
  unfold advOf
  rw [Agree.u4 hh (o := 40) (by decide), hl, hp]
  congr 1
  funext i
  by_cases hi : i < lenAt d A
  · simp only [hi, ↓reduceIte, Agree.at hn (o := 8 * i) (by omega)]
  · simp only [hi, ↓reduceIte]

/-- **The trace's decoder** reads its headers and their elements. -/
theorem trOf_congr {T : BitVec 64} (hh : Agree d d' T 168)
    (hr : ∀ t < 6, Agree d d' (ptrAt d (at' T (24 * t))) (4 * lenAt d (at' T (24 * t))))
    (hb : Agree d d' (ptrAt d (at' T 144)) (4 * lenAt d (at' T 144))) : trOf d' T = trOf d T := by
  unfold trOf
  rw [ptr_eq hh (o := 144) (by decide), len_eq hh (o := 144) (by decide)]
  congr 1
  · funext t
    by_cases ht : t < 6
    · simp only [ht, ↓reduceIte]
      rw [ptr_eq hh (o := 24 * t) (by omega), len_eq hh (o := 24 * t) (by omega), u32s_congr (hr t ht)]
    · simp only [ht, ↓reduceIte]
  · funext i
    by_cases hi : i < lenAt d (at' T 144)
    · simp only [hi, ↓reduceIte, Agree.u4 hb (o := 4 * i) (by omega)]
    · simp only [hi, ↓reduceIte]

end

end X86.Pilot.ExecScalarsCongr
