module

public import ProverAsm.Runtime.LibcWitness.OneWorker
public import ProverAsm.Runtime.LibcWitness.Alloc
public import ProverAsm.Runtime.Late

/-!
# A dispatch site from the opening of the dispatch to the call of `drain`, on a host with one worker

`open_run`: a site that opens the dispatch as `QuietOpen` says runs, by its bound `μ`, to the call of `drain`. It has written only its own slots, the
stack, the generation, the parker words of started workers (`Prk`) and `Pool::entry`, which is `0`. So the memory at the call is `m`'s, but on `drain`'s
stack and these parker words (`Opens.eq`), which are bytes that each worker has for itself (`Disp.Local`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LocalJob

public section

/-- The parker words of the workers that had started at `o`. -/
@[expose] def Prk (T : Nat) (wp : BitVec 64) (o : DataMem) (q : BitVec 64) : Prop :=
  ∃ i, 0 < i ∧ i < T ∧ WordAt o (onceAddr wp i) 4 0 ∧ InRange (parkerOf o wp i) 4 q

/-- What the site writes between the opening and the call, but for `Pool::entry`. -/
@[expose] def SiteW (S T : Nat) (wp : BitVec 64) (priv : BitVec 64 → Prop) (o : DataMem) (m : MachineData) (q : BitVec 64) : Prop :=
  priv q ∨ scratchRet m (S + drainFrame) q ∨ InRange (reg m .rdi) 8 q ∨ Prk T wp o q

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
  {job : Job} {wp : BitVec 64} {m : MachineData}

/-- A started worker's parker word is in its record, which its thread writes. -/
theorem prk_start (P : PoolThere S T tbs off cell σ lines job wp m) {o : DataMem} (hw : Woken T wp σ.thr m.dmem o) {q : BitVec 64}
    (h : Prk T wp o q) : StartMem σ T tbs q := by
  obtain ⟨i, h0, hi, ho, hq⟩ := h
  have e : threadOf o wp i = σ.thr i := by
    by_cases hm : WordAt m.dmem (onceAddr wp i) 4 0
    · exact ((hw i h0 hi).1 hm).2.trans ((P.live.2.2.2 i h0 hi).2.2 hm)
    · exact (hw i h0 hi).2 hm ho
  exact .inl ⟨i, h0, hi, .inl (e ▸ prk_rec hq)⟩

/-- The workers' array is off the `Pool`. -/
theorem arr_pool (hrt : RtAt rt σ m.dmem) (P : PoolThere S T tbs off cell σ lines job wp m) {q : BitVec 64}
    (h : InRange wp (workerBytes * T) q) : ¬ InRange (reg m .rdi) poolBytes q :=
  apart_off (live_apart hrt.2.1.2.1 _ P.live.2.1 _ P.live.1 fun e => by
    have := congrArg Prod.snd e
    simp only [workerBytes, poolBytes] at this
    omega) (hrt.2.1.2.2 _ P.live.2.1).2.1 (hrt.2.1.2.2 _ P.live.1).2.1 h

omit [Host] in
theorem addr_two (a : BitVec 64) (x y : Nat) : a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

omit [Host] in
/-- Two memories with the same array have the same started workers, at the same records. -/
theorem started_congr {d d' : DataMem} (hT : workerBytes * T ≤ 2 ^ 64) (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) {i : Nat}
    (hi : i < T) : (WordAt d (onceAddr wp i) 4 0 → WordAt d' (onceAddr wp i) 4 0) ∧ parkerOf d' wp i = parkerOf d wp i := by
  have h' : ∀ k < 24, d'.get? (wp + BitVec.ofNat 64 (workerBytes * i + k)) = d.get? (wp + BitVec.ofNat 64 (workerBytes * i + k)) := fun k hk =>
    h _ (inRange_ofNat (by unfold workerBytes; omega) hT)
  refine ⟨fun hw => hw.of_agree fun j hj => ?_, ?_⟩
  · unfold onceAddr
    rw [addr_two, Nat.add_assoc]
    exact h' _ (by unfold workerOnce; omega)
  · unfold parkerOf
    rw [wordOf_congr fun j hj => ?_]
    rw [addr_two]
    exact h' j (by omega)

omit [Host] in
theorem entry_pool {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 poolEntry) 8 q) : InRange p poolBytes q := counts_pool (.inl h)

omit [Host] in
theorem gen_pool {p q : BitVec 64} (h : InRange p 8 q) : InRange p poolBytes q := Nat.lt_of_lt_of_le h (by decide)

omit [Host] in
theorem gen_entry {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 poolEntry) 8 q) : ¬ InRange p 8 q := by
  unfold InRange poolEntry at *
  bv_omega

variable {slot priv : BitVec 64 → Prop} {o : MachineState} {J : MachineState → Prop} {μ : MachineState → Nat}

/-- What is off the site's writes: the workers' array and `Pool::entry`. -/
theorem site_off (hrt : RtAt rt σ m.dmem) (P : PoolThere S T tbs off cell σ lines job wp m)
    (hpv : ∀ q, priv q → ¬ InRange (reg m .rdi) poolBytes q ∧ ¬ InRange wp (workerBytes * T) q)
    (hw : Woken T wp σ.thr m.dmem o.data.dmem) :
    (∀ q, InRange wp (workerBytes * T) q → ¬ SiteW S T wp priv o.data.dmem m q ∧ ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q) ∧
      ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q → ¬ SiteW S T wp priv o.data.dmem m q := by
  refine ⟨fun q hq => ⟨?_, fun h => arr_pool hrt P hq (entry_pool h)⟩, fun q hq => ?_⟩
  · rintro (h | h | h | h)
    · exact (hpv q h).2 hq
    · exact (P.far q (.inl ⟨P.two, .inr (.inl hq)⟩)).2 h
    · exact arr_pool hrt P hq (gen_pool h)
    · exact (P.late P.two q (.inl (prk_start P hw h))).2.1 hq
  · rintro (h | h | h | h)
    · exact (hpv q h).1 (entry_pool hq)
    · exact (P.far q (.inl ⟨P.two, .inl (entry_pool hq)⟩)).2 h
    · exact gen_entry hq h
    · exact (P.late P.two q (.inl (prk_start P hw h))).1 (entry_pool hq)

/-- The site at its call of `drain`. -/
structure Opens (S T : Nat) (wp : BitVec 64) (priv : BitVec 64 → Prop) (o : MachineState) (m : MachineData) (J : MachineState → Prop) (st : MachineState) :
    Prop where
  j : J st
  pc : st.pc = Kraken.label! drainLabel
  rsp : rspOf st.data = rspOf m
  rdi : reg st.data .rdi = reg m .rdi
  kept : Kept o.data.dmem st.data.dmem
  entry : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0
  same : SameOutside o.data.dmem st.data.dmem fun q ↦ SiteW S T wp priv o.data.dmem m q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q

/-- **The site reaches the call of `drain`.** -/
theorem open_run (hall : Host.prog.all plain = true) (hfx : ∀ S, FutexWakeSpec S) (hstk : StackOk m (S + drainFrame)) (hrt : RtAt rt σ m.dmem)
    (P : PoolThere S T tbs off cell σ lines job wp m)
    (hpv : ∀ q, priv q → ¬ InRange (reg m .rdi) poolBytes q ∧ ¬ InRange wp (workerBytes * T) q)
    (hq : QuietOpen Host.exe rt S T wp σ slot priv o m J μ) :
    Eventually (step1 Host.exe) (Opens S T wp priv o m J) o := by
  obtain ⟨harr, hent⟩ := site_off hrt P hpv hq.woken
  have hT : workerBytes * T ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_lt_of_le (hrt.2.1.2.2 _ P.live.2.1).2.2.2.1 (by decide))
  suffices key : ∀ n st, μ st = n → J st → Kept o.data.dmem st.data.dmem → WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 →
      SameOutside o.data.dmem st.data.dmem (fun q ↦ SiteW S T wp priv o.data.dmem m q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q) →
      Eventually (step1 Host.exe) (Opens S T wp priv o m J) st from
    .step _ _ (step1In_frame hall hq.opens) fun st ⟨⟨h1, h2⟩, hf⟩ => key _ st rfl h2 hf.2 h1 fun q hq => hf.1 q fun h => hq (.inr h)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro st hn hJ hk hw hs
    have go : ∀ (W : BitVec 64 → Prop) (st' : MachineState), (∀ q, W q → SiteW S T wp priv o.data.dmem m q) → J st' ∧ μ st' < μ st →
        Fr W st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) (Opens S T wp priv o m J) st' := fun W st' hW ⟨hJ', hl⟩ hf =>
      ih _ (hn ▸ hl) st' rfl hJ' (fun q h => hf.2 q (hk q h)) (hw.of_agree fun i hi => hf.1 _ fun h => hent _ (inRange_ofNat hi (by decide)) (hW _ h))
        fun q h => (hf.1 q fun h' => h (.inl (hW q h'))).trans (hs q h)
    rcases hq.quiet st hJ with ⟨h1, h2, h3⟩ | ⟨a, -, h⟩ | ⟨a, ha, -, h⟩ | ⟨S', -, hS, hr, hpc, hpre, hdf, hpost⟩
    · exact .done _ ⟨hJ, h1, h2, h3, hk, hw, hs⟩
    · refine .step _ _ (step1In_frame hall h) fun st' ⟨h1, h2⟩ => go _ st' ?_ h1 h2
      rintro q (h | h)
      · exact .inl h
      · obtain ⟨i, hi, rfl⟩ := InRange.offset h
        exact .inr (.inl (slot_scratchRet hstk hi))
    · refine .step _ _ (step1In_frame hall h) fun st' ⟨h1, h2⟩ => go _ st' (fun q h => ?_) h1 h2
      rcases ha with rfl | ⟨i, h0, hi, hon, rfl⟩
      · exact .inr (.inr (.inl h))
      · obtain ⟨e1, e2⟩ := started_congr (d := st.data.dmem) (d' := o.data.dmem) hT
          (fun q hq => (hs q fun h' => h'.elim (harr q hq).1 (harr q hq).2).symm) hi
        exact .inr (.inr (.inr ⟨i, h0, hi, e1 hon, by rw [e2]; exact h⟩))
    · refine (Spec.apply (hfx S') hpc ⟨hpre, hdf⟩).bind fun st' h => go (scratch st.data S') st' (fun q h' => ?_) (hpost st' h) ⟨h.2.2.1.1, h.2.2.1.2.2⟩
      have h'' : scratch m S' q := by unfold scratch at *; rwa [hr] at h'
      exact .inr (.inl (scratch_scratchRet (scratch_mono' hstk hS h'')))

/-- **The memory at the call is `m`'s**, but on `drain`'s stack and the started workers' parker words. -/
theorem Opens.eq {st : MachineState} (h : Opens S T wp priv o m J st) (hq : QuietOpen Host.exe rt S T wp σ slot priv o m J μ)
    (hen : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0) (hstk : StackOk m (S + drainFrame)) {q : BitVec 64}
    (h1 : ¬ scratch m (S + drainFrame) q) (h2 : ¬ Prk T wp o.data.dmem q) : st.data.dmem.get? q = m.dmem.get? q := by
  have hl := (hq.last st h.j h.pc h.rsp h.rdi).2
  by_cases a : priv q
  · exact hl q (.inl a)
  by_cases b : InRange (rspOf m) 8 q
  · exact hl q (.inr (.inl b))
  by_cases c : InRange (reg m .rdi) 8 q
  · exact hl q (.inr (.inr c))
  by_cases e : InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
  · obtain ⟨i, hi, rfl⟩ := InRange.offset e
    rw [h.entry.byte hi, hen.byte hi]
  have s : ¬ scratchRet m (S + drainFrame) q := fun h' => by
    have h3 := hstk.1
    have h4 := hstk.2.1
    unfold scratch at h1
    unfold scratchRet at h'
    unfold InRange at *
    bv_omega
  rw [h.same q fun h' => h'.elim (fun h' => h'.elim a fun h' => h'.elim s fun h' => h'.elim c h2) e]
  exact (hq.same q a s c e fun i h0 hi hw h' => h2 ⟨i, h0, hi, hw, h'⟩).symm

end

end

end ProverAsm.Runtime.LibcWitness
