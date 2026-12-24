module

public import ProverX64V3Clmul.Ntt.HandOver.Rows
public import ProverAsm.Commit.X64.Mem

/-!
# The hand-over's invariant through the sink's steps (the `ReadySteps` lift of the held draft R1'(a))

The pool's linearizable contract takes `ReadySteps` on the job's invariant (`HandOverSpec`'s `HoArgs.Inv`), whose
run invariant must survive each of the claims' steps. The sink's admissibility gives `ReadySteps` on the sink's
invariant `j.Inv` only. `readySteps_lift` lifts it to `HoArgs.Inv` from the held draft's per-step facts: a step
writes only the claim's footprint `W` (inside the sink's bytes `J`) and the blocks `B` of its result (inside the
heap), and the heap after a step holds only bytes of the heap before it or of `Fresh`; with `J` off the job's
regions `rs` (`SinkCallCtx.apart`), the sink's call slot among them, and `Fresh` off `rs`.

- `HoArgs.Env`: the invariant's clauses on the job's regions (the environment, the captures, `first_row`,
  `log_rows`, the window mapped, the call slot); `inv_iff`: the invariant is `Env`, the sink's invariant and the
  heap off `rs`;
- `Env.of_agree`: `Env` moves to memory that agrees on `rs`;
- `Env.rs_mapped`: under `Env` every byte of `rs` is mapped (so `Fresh`, which holds every unmapped byte, is off
  `rs` once it is off the mapped bytes of `rs`);
- `fresh_off_rs`: from `Fresh` off the mapped protected bytes at one memory with `Env`;
- `readySteps_lift`.

No per-step `Kept` is needed: `Env` is carried by byte equality on `rs`, the heap clause by the heap's growth,
and `j.Inv` by the sink's own run invariant.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

namespace HoArgs

variable (x : HoArgs)

/-- **The invariant's clauses on the job's regions**: the environment, the captures, `first_row`, `log_rows`,
the window mapped, the sink's call slot. -/
def Env (d : DataMem) : Prop :=
  ChunksEnvAt d x.env x.e x.clp x.hs x.view x.w (x.numNtts * 2 ^ x.lr) (x.held * x.numNtts) ∧
    WordsAt d x.hs [(0, x.s.data.toNat), (8, x.s.vtable.toNat), (16, x.pf.toNat), (24, x.pl.toNat)] ∧
    UsizeAt d x.pf x.firstRow ∧ BytesAt d x.pl [UInt8.ofNat x.lr] ∧ Mapped d x.w (8 * (x.held * x.numNtts)) ∧
    VtableSlotAt d x.s.vtable vtableCall x.s.entry

/-- The heap's blocks hold no byte of the job's regions. -/
def HeapOff (d : DataMem) : Prop := ∀ p, HeapAt x.H d p → ¬ InRegions x.rs p

variable {x}

theorem heapOff_iff {d : DataMem} :
    x.HeapOff d ↔ ∀ b ∈ x.H d, ∀ i < b.2, ¬ InRegions x.rs (b.1 + BitVec.ofNat 64 i) := by
  constructor
  · exact fun h b hb i hi ↦ h _ ⟨b, hb, inRange_add' hi⟩
  · rintro h p ⟨b, hb, hin⟩
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    exact h b hb i hi

/-- **The invariant is `Env`, the sink's invariant and the heap off the job's regions.** -/
theorem inv_iff {d : DataMem} : x.Inv d ↔ x.Env d ∧ x.j.Inv d ∧ x.HeapOff d := by
  rw [heapOff_iff]
  exact ⟨fun ⟨a, b, c, e, f, g, h, k⟩ ↦ ⟨⟨a, b, c, e, f, g⟩, h, k⟩,
    fun ⟨⟨a, b, c, e, f, g⟩, h, k⟩ ↦ ⟨a, b, c, e, f, g, h, k⟩⟩

/-- **`Env` moves** to memory that agrees on the job's regions. -/
theorem Env.of_agree {d d' : DataMem} (hi : x.Env d) (hag : ∀ p, InRegions x.rs p → d'.get? p = d.get? p) :
    x.Env d' := by
  have hR : ∀ r ∈ x.rs, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ hag _ ⟨r, hr, inRange_add' hi⟩
  have U : ∀ {r : BitVec 64 × Nat} {o n : Nat}, r ∈ x.rs → o + 8 ≤ r.2 → UsizeAt d (r.1 + BitVec.ofNat 64 o) n →
      UsizeAt d' (r.1 + BitVec.ofNat 64 o) n :=
    fun hr ho hu ↦ usize_of_agree hu fun i hi ↦ by rw [Sym.addr_add]; exact hR _ hr _ (by omega)
  have U0 : ∀ {r : BitVec 64 × Nat} {n : Nat}, r ∈ x.rs → 8 ≤ r.2 → UsizeAt d r.1 n → UsizeAt d' r.1 n :=
    fun hr ho hu ↦ usize_of_agree hu fun i hi ↦ hR _ hr _ (by omega)
  obtain ⟨⟨he, he0, he8, hc, hv0, hv8, hv16⟩, hw, hpf, hpl, hwin, hvt⟩ := hi
  refine ⟨⟨U0 (r := (x.env, 8)) (by simp [HoArgs.rs]) le_rfl he, U0 (r := (x.e, 16)) (by simp [HoArgs.rs])
      (by simp) he0, U (r := (x.e, 16)) (by simp [HoArgs.rs]) le_rfl he8,
      U0 (r := (x.clp, 8)) (by simp [HoArgs.rs]) le_rfl hc, U0 (r := (x.view, 24)) (by simp [HoArgs.rs])
      (by simp) hv0, U (r := (x.view, 24)) (by simp [HoArgs.rs]) (by simp) hv8,
      U (r := (x.view, 24)) (by simp [HoArgs.rs]) le_rfl hv16⟩, fun q hq ↦ ?_,
    U0 (r := (x.pf, 8)) (by simp [HoArgs.rs]) le_rfl hpf, fun i hi ↦ ?_, fun i hi ↦ ?_,
    ⟨hvt.1.of_agree fun i hi ↦ hR (x.s.vtable + BitVec.ofNat 64 vtableCall, 8) (by simp [HoArgs.rs]) i hi,
      hvt.2⟩⟩
  · have h32 : q.1 + 8 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp
    exact U (r := (x.hs, 32)) (by simp [HoArgs.rs]) h32 (hw q hq)
  · rw [hR (x.pl, 1) (by simp [HoArgs.rs]) i hi]
    exact hpl i hi
  · rw [show x.w + BitVec.ofNat 64 i = (winRegion x.w x.numNtts x.held).1 + BitVec.ofNat 64 i from rfl,
      hR (winRegion x.w x.numNtts x.held) (by simp [HoArgs.rs]) i hi]
    exact hwin i hi

/-- A `usize`'s bytes are mapped. -/
theorem mapped_of_usize {d : DataMem} {a : BitVec 64} {n o i : Nat} (hu : UsizeAt d (a + BitVec.ofNat 64 o) n)
    (h1 : o ≤ i) (h2 : i < o + 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have e : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) := by
    rw [Sym.addr_add, Nat.add_sub_cancel' h1]
  rw [e, hu.2 (i - o) (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
  rfl

/-- **Every byte of the job's regions is mapped** under `Env`: the regions' words are in memory, the window
mapped. -/
theorem Env.rs_mapped {d : DataMem} (hi : x.Env d) {p : BitVec 64} (hp : InRegions x.rs p) :
    (d.get? p).isSome := by
  obtain ⟨⟨he, he0, he8, hc, hv0, hv8, hv16⟩, hw, hpf, hpl, hwin, hvt⟩ := hi
  obtain ⟨r, hr, hin⟩ := hp
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
  have z : ∀ {a : BitVec 64} {n : Nat}, UsizeAt d a n → UsizeAt d (a + BitVec.ofNat 64 0) n := fun h ↦ by
    simpa using h
  simp only [HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mapped_of_usize (z he) (Nat.zero_le _) (by simpa using hi)
  · by_cases h8 : i < 8
    · exact mapped_of_usize (z he0) (Nat.zero_le _) (by omega)
    · exact mapped_of_usize he8 (by omega) (by simp at hi; omega)
  · exact mapped_of_usize (z hc) (Nat.zero_le _) (by simpa using hi)
  · simp only at hi
    by_cases h8 : i < 8
    · exact mapped_of_usize (z hv0) (Nat.zero_le _) (by omega)
    · by_cases h16 : i < 16
      · exact mapped_of_usize hv8 (by omega) (by omega)
      · exact mapped_of_usize hv16 (by omega) (by omega)
  · simp only at hi
    by_cases h8 : i < 8
    · exact mapped_of_usize (hw (0, x.s.data.toNat) (by simp)) (Nat.zero_le _) (by omega)
    · by_cases h16 : i < 16
      · exact mapped_of_usize (hw (8, x.s.vtable.toNat) (by simp)) (by omega) (by omega)
      · by_cases h24 : i < 24
        · exact mapped_of_usize (hw (16, x.pf.toNat) (by simp)) (by omega) (by omega)
        · exact mapped_of_usize (hw (24, x.pl.toNat) (by simp)) (by omega) (by omega)
  · exact mapped_of_usize (z hpf) (Nat.zero_le _) (by simpa using hi)
  · simp only at hi
    rw [show i = 0 by omega, hpl 0 (by simp)]
    rfl
  · exact hvt.1.1 i hi
  · exact hwin i hi

/-- **`Fresh` holds no byte of the job's regions**, from `Fresh` off the regions' mapped bytes at one memory
with `Env` (as the held draft states it at `transform`'s entry: `RtMem ⊆ Fresh` puts every unmapped byte in
`Fresh`, so the separation can only cover mapped bytes). -/
theorem fresh_off_rs {Fresh : BitVec 64 → Prop} {d0 : DataMem} (hE : x.Env d0)
    (hF : ∀ p, InRegions x.rs p → (d0.get? p).isSome → ¬ Fresh p) {p : BitVec 64} (hp : InRegions x.rs p) :
    ¬ Fresh p :=
  hF p hp (hE.rs_mapped hp)

/-- **`Fresh` off protected bytes `X`, transported from one memory**: from the bytes of `X` mapped in `d0` (the
dispatch's bytes at `transform`'s entry: the frame by `StackOk`, the call slot by `VtableSlotAt`, the window by
`WindowAt`) and `Fresh` off the mapped bytes of `X` in `d0` (the held draft's `TransformPre` clause at the entry).
`Fresh` is a fixed set, so no later memory is involved: no `Kept` backwards. -/
theorem fresh_off_of_entry {X Fresh : BitVec 64 → Prop} {d0 : DataMem} (hM : ∀ p, X p → (d0.get? p).isSome)
    (hF : ∀ p, (d0.get? p).isSome → X p → ¬ Fresh p) {p : BitVec 64} (hp : X p) : ¬ Fresh p :=
  hF p (hM p hp) hp

/-- **The generic `ReadySteps` lift**: from `ReadySteps` on the sink's invariant `Inv`, for a part `E` of the job's
invariant that reads only the bytes `X` (`hE`), steps that keep `X` while the heap is off `X` (`hX`), and a heap
whose new bytes are `Fresh`, off `X`: `ReadySteps` on `Inv`, `E` and the heap off `X`, from memory with `Pre` and
those. The deep pass's job takes it with its own steps (its window write, off `X`) beside the sink's. -/
theorem readySteps_lift_gen {L : Type} {Pre Inv E : DataMem → Prop} {l0 : Claim → L}
    {Ready : Claim → DataMem → Prop} {steps : Claim → List (DataMem × L → DataMem × L)} {n : Nat}
    {H : DataMem → List (BitVec 64 × Nat)} {X Fresh : BitVec 64 → Prop}
    (h : ReadySteps Pre Inv l0 Ready steps n)
    (hE : ∀ d d', E d → (∀ p, X p → d'.get? p = d.get? p) → E d')
    (hX : ∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s, (∀ p, HeapAt H s.1 p → ¬ X p) →
      ∀ p, X p → (f s).1.get? p = s.1.get? p)
    (hheap : ∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s p, HeapAt H (f s).1 p → HeapAt H s.1 p ∨ Fresh p)
    (hFX : ∀ p, X p → ¬ Fresh p) :
    ReadySteps (fun d ↦ Pre d ∧ E d ∧ ∀ p, HeapAt H d p → ¬ X p)
      (fun d ↦ Inv d ∧ E d ∧ ∀ p, HeapAt H d p → ¬ X p) l0 Ready steps n := by
  obtain ⟨Q, h0, hQI, hQs, hR⟩ := h
  refine ⟨fun s ↦ Q s ∧ E s.1 ∧ ∀ p, HeapAt H s.1 p → ¬ X p, fun d ⟨hp, he, ho⟩ ↦ ⟨h0 d hp, he, ho⟩,
    fun s ⟨hq, he, ho⟩ ↦ ⟨hQI s hq, he, ho⟩, fun c hc f hf s ⟨hq, he, ho⟩ ↦ ?_,
    fun c c' hc hc' hap f hf s hq hr ↦ hR c c' hc hc' hap f hf s hq.1 hr⟩
  refine ⟨hQs c hc f hf s hq, hE _ _ he (hX c hc f hf (s.1, s.2 c) ho), fun p hh hp ↦ ?_⟩
  exact (hheap c hc f hf (s.1, s.2 c) p hh).elim (ho p · hp) (hFX p hp)

/-- **The generic lift with a part carried apart** (the deep pass's window, mapped: `E` reads the regions `X` and
needs `M`, which each step keeps, as the claim's own window write keeps the window mapped): as
`readySteps_lift_gen`, `E` moving to memory that agrees on `X` and meets `M`. -/
theorem readySteps_lift_gen2 {L : Type} {Pre Inv E M : DataMem → Prop} {l0 : Claim → L}
    {Ready : Claim → DataMem → Prop} {steps : Claim → List (DataMem × L → DataMem × L)} {n : Nat}
    {H : DataMem → List (BitVec 64 × Nat)} {X Fresh : BitVec 64 → Prop}
    (h : ReadySteps Pre Inv l0 Ready steps n)
    (hE : ∀ d d', E d → (∀ p, X p → d'.get? p = d.get? p) → M d' → E d')
    (hM : ∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s, M s.1 → M (f s).1)
    (hEM : ∀ d, E d → M d)
    (hX : ∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s, (∀ p, HeapAt H s.1 p → ¬ X p) →
      ∀ p, X p → (f s).1.get? p = s.1.get? p)
    (hheap : ∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s p, HeapAt H (f s).1 p → HeapAt H s.1 p ∨ Fresh p)
    (hFX : ∀ p, X p → ¬ Fresh p) :
    ReadySteps (fun d ↦ Pre d ∧ E d ∧ ∀ p, HeapAt H d p → ¬ X p)
      (fun d ↦ Inv d ∧ E d ∧ ∀ p, HeapAt H d p → ¬ X p) l0 Ready steps n := by
    obtain ⟨Q, h0, hQI, hQs, hR⟩ := h
    refine ⟨fun s ↦ Q s ∧ E s.1 ∧ ∀ p, HeapAt H s.1 p → ¬ X p, fun d ⟨hp, he, ho⟩ ↦ ⟨h0 d hp, he, ho⟩,
      fun s ⟨hq, he, ho⟩ ↦ ⟨hQI s hq, he, ho⟩, fun c hc f hf s ⟨hq, he, ho⟩ ↦ ?_,
      fun c c' hc hc' hap f hf s hq hr ↦ hR c c' hc hc' hap f hf s hq.1 hr⟩
    refine ⟨hQs c hc f hf s hq, hE _ _ he (hX c hc f hf (s.1, s.2 c) ho) (hM c hc f hf (s.1, s.2 c) (hEM _ he)),
      fun p hh hp ↦ ?_⟩
    exact (hheap c hc f hf (s.1, s.2 c) p hh).elim (ho p · hp) (hFX p hp)

/-- **The `ReadySteps` lift**: from the sink's `ReadySteps` on its invariant, for steps that write only the
claim's footprint `W` (inside `J`) and the blocks `B` of their result (inside the heap), with the heap after a
step holding only bytes of the heap before it or of `Fresh`, `J` and `Fresh` off the job's regions: `ReadySteps`
on the job's invariant, from memory with the sink's `Pre` and the job's invariant. -/
theorem readySteps_lift {L : Type} {Pre : DataMem → Prop} {l0 : Claim → L} {Ready : Claim → DataMem → Prop}
    {steps : Claim → List (DataMem × L → DataMem × L)} {n : Nat} {W : Claim → BitVec 64 → Prop}
    {B : DataMem → BitVec 64 → Prop} {Fresh : BitVec 64 → Prop}
    (h : ReadySteps Pre x.j.Inv l0 Ready steps n)
    (hfoot : ∀ c, ∀ f ∈ steps c, ∀ s, SameOutside s.1 (f s).1 (fun p ↦ W c p ∨ B (f s).1 p))
    (hheap : ∀ c, ∀ f ∈ steps c, ∀ s p, HeapAt x.H (f s).1 p → HeapAt x.H s.1 p ∨ Fresh p)
    (hBH : ∀ d p, B d p → ∃ b ∈ x.H d, InRange b.1 b.2 p) (hWJ : ∀ c p, W c p → x.J p)
    (hJrs : ∀ p, InRegions x.rs p → ¬ x.J p) (hFrs : ∀ p, InRegions x.rs p → ¬ Fresh p) :
    ReadySteps (fun d ↦ Pre d ∧ x.Inv d) x.Inv l0 Ready steps n := by
  have hg := readySteps_lift_gen (E := x.Env) (H := x.H) (X := InRegions x.rs) (Fresh := Fresh) h
    (fun _ _ he hag ↦ he.of_agree hag)
    (fun c _ f hf s ho p hp ↦ hfoot c f hf s p fun hw ↦ hw.elim (fun hw ↦ hJrs p hp (hWJ c p hw)) fun hb ↦
      ((hheap c f hf s p (hBH _ p hb)).elim (ho p · hp) (hFrs p hp)))
    (fun c _ f hf s p hh ↦ hheap c f hf s p hh) hFrs
  obtain ⟨Q, h0, hQI, hQs, hR⟩ := hg
  exact ⟨Q, fun d ⟨hp, hi⟩ ↦ h0 d ⟨hp, (inv_iff.mp hi).1, (inv_iff.mp hi).2.2⟩,
    fun s hq ↦ inv_iff.mpr ⟨(hQI s hq).2.1, (hQI s hq).1, (hQI s hq).2.2⟩, hQs, hR⟩

end HoArgs

end

end ProverX64V3Clmul.Ntt.HandOver
