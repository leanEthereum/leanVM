module

public import X86.Pilot.RoundMul

/-!
# `Sumcheck::round`: the transcript between `add_round_poly` and `poly_eval`

`TEq`: two transcript states that agree on the 25 lanes and the pending count, which `observeAll` keeps (`TAt`
reads no more). `Mid m t`: back from `add_round_poly` (`t = t1 m`) or from the sample (`t = t2 m`), what the rest
needs, relative to the entry.
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Model.Keccak

@[expose] public section

/-- Two states with the same lanes and count. -/
def TEq (t t' : T) : Prop := (∀ j < 25, t.ln j = t'.ln j) ∧ t.n = t'.n

theorem TEq.stT {t t' : T} (h : TEq t t') : stT t = stT t' := by
  unfold ProverTr.stT
  exact congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (h.1 j.val j.isLt))

theorem TEq.absorb {t t' : T} (h : TEq t t') (c0 c1 tag : BitVec 64) :
    TEq (ProverTr.absorb t c0 c1 tag) (ProverTr.absorb t' c0 c1 tag) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · unfold ProverTr.absorb
    dsimp only
    rw [h.2, h.stT]
    split
    · rfl
    · split
      · rfl
      · exact h.1 j hj
  · unfold ProverTr.absorb
    dsimp only
    rw [h.2]

theorem TEq.observeAll {t t' : T} (h : TEq t t') (xs : List (List (BitVec 64))) :
    TEq (ProverTr.observeAll t xs) (ProverTr.observeAll t' xs) := by
  induction xs generalizing t t' with
  | nil => exact h
  | cons x xs ih => exact ih (h.absorb _ _ _)

theorem TEq.tAt {d : DataMem} {s : BitVec 64} {t t' : T} (h : TEq t t') (ht : TAt d s t) : TAt d s t' :=
  ⟨fun j hj => (ht.1 j hj).trans (h.1 j hj), by rw [ht.2, h.2]⟩

/-- `tOf` over words that agree. -/
theorem teq_tOf {d d' : DataMem} {s : BitVec 64}
    (h : ∀ o, o + 8 ≤ 232 → word d' (s + BitVec.ofNat 64 (24 + o)) = word d (s + BitVec.ofNat 64 (24 + o))) :
    TEq (tOf d' s) (tOf d s) :=
  ⟨fun j hj => h (8 * j) (by omega), by
    show (word d' (s + BitVec.ofNat 64 224)).toNat = (word d (s + BitVec.ofNat 64 224)).toNat
    rw [h 200 (by decide)]⟩

variable [AllocModel] [XHostV]

/-- What `add_round_poly` and the sample may change, from the entry. -/
def FrA (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (psOf m) 256 q ∨ InRange (ptrS m) (blkS m) q ∨ InRange base size q ∨ InRange (W 760 m) (stack + 760) q ∨
    m.dmem.get? q = none

/-- The stream's block at `d`: each byte the entry's stream block's or not data memory at the entry. -/
def OldS (m : MachineData) (d : DataMem) : Prop :=
  ∀ i < capAt d (vS m) * 16, InRange (ptrS m) (blkS m) (ptrAt d (vS m) + BitVec.ofNat 64 i) ∨
    m.dmem.get? (ptrAt d (vS m) + BitVec.ofNat 64 i) = none

omit [AllocModel] [XHostV] in
theorem OldS.toV {m : MachineData} {d : DataMem} (h : OldS m d) : OldV m d (vS m) := fun i hi =>
  (h i hi).elim (fun h => .inl (.inl h)) .inr

/-- The registry's entries of data bytes outside the entry's stream block kept. -/
def LiveS (m : MachineData) (d : DataMem) : Prop :=
  ∀ q, (m.dmem.get? q).isSome → ¬InRange (ptrS m) (blkS m) q → live d q = live m.dmem q

/-- Back from `add_round_poly` or the sample, the transcript `t`. -/
structure Mid (m : MachineData) (t : T) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = B m + BitVec.ofNat 64 16
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (B m) (wsC m)
  df : st.data.df = m.df
  tr : TAt st.data.dmem (psOf m) t
  gr : word st.data.dmem (psOf m) = 0
  vec : VecAt st.data.dmem (vS m) 16
  len : lenAt st.data.dmem (vS m) = lenS m + 2
  el : elems st.data.dmem (ptrAt st.data.dmem (vS m)) 2 (lenS m + 2) = ysS m ++ sent m
  old : OldS m st.data.dmem
  live : LiveS m st.data.dmem
  fr : SameOutside m.dmem st.data.dmem (FrA m)
  ko : KeptOut m.dmem st.data.dmem (InRange (ptrS m) (blkS m))

/-- A word of a range apart from the stack window, through writes below the return address. -/
theorem keepW {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (W 760 m) (stack + 760))) {a : BitVec 64} {n : Nat}
    (ha : Apart a n (W 760 m) (stack + 792)) (hn : NoWrap a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => out_W ha hn hpre.fN (o + i) (by omega_only [ho, hi])
    (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h)

omit [AllocModel] [XHostV] in
/-- A byte not data memory after writes to mapped bytes, nothing freed, was not before. -/
theorem none_back1 {m : MachineData} {d : DataMem} {X : BitVec 64 → Prop} (hX : ∀ q, X q → (m.dmem.get? q).isSome)
    (hf : SameOutside m.dmem d X) (hk : Kept m.dmem d) {q : BitVec 64} (hq : d.get? q = none) :
    m.dmem.get? q = none := by
  by_cases h : X q
  · have := hk _ (hX q h)
    rw [hq] at this
    cases this
  · rw [← hf q h]
    exact hq

/-- The stack window's part below the return address is data memory. -/
theorem w_some {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (W 760 m) (stack + 760) q) :
    (m.dmem.get? q).isSome :=
  AddScalar.mapped_in (hpre.fM.mono (by omega_only [])) h

/-- The prover state's range apart from the stack window. -/
theorem ps_apart {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 256) (hn : 0 < n) :
    Apart (psOf m + BitVec.ofNat 64 o) n (W 760 m) (stack + 792) := by
  obtain ⟨-, hW, h0, w0, -, -, p0, pW, -, -, -, -, -, -⟩ := geo hpre
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega_only [p0, h, hn])]
  omega_only [hW, h0, w0, pW, h]

theorem ps_nw {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 256) (hn : 0 < n) :
    NoWrap (psOf m + BitVec.ofNat 64 o) n := by
  obtain ⟨-, -, -, -, -, -, p0, -, -, -, -, -, -, -⟩ := geo hpre
  unfold NoWrap
  rw [toNat_add_ofNat _ _ (by omega_only [p0, h, hn])]
  omega_only [p0, h]

end

end X86.Pilot.Round
