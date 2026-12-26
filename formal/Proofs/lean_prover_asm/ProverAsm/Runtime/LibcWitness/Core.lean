module

public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.LibcWitness.AllocBlocks
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# The allocator's core

`core`: from `libcw_core` with the size `n` in RDI, the allocator reaches `libcw_disp` with R8,
R9, R10, RSP and the callee-saved registers kept, and either RAX `0` and memory unchanged (the
heap is full) or RAX a block `q` that `AllocOk` describes: the runtime moved to `grant σ q n`, its
invariant holding, memory changed only where the runtime owned it, the block mapped, aligned to 16
and taken from the runtime's memory.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- An allocation of `n` bytes from `m` that left `d` with the block `q`. -/
structure AllocOk [Kraken.Labels] (σ : RtState) (m : MachineData) (d : DataMem) (q : BitVec 64) (n : Nat) :
    Prop where
  inv : ∃ h, HeapInv (grant σ q n) d h
  apart : LiveApart (grant σ q n) d
  same : SameOutside m.dmem d σ.own
  unm : ∀ p, (m.dmem.get? p).isNone → d.get? p = m.dmem.get? p
  kept : Kept m.dmem d
  mapped : Mapped d q n
  nowrap : NoWrap q n
  own : ∀ i < max n 1, σ.own (q + BitVec.ofNat 64 i)
  al : q.toNat % 16 = 0
  ne : q ≠ 0
  got : GotSlots (grant σ q n) d

/-- The registers the core keeps. -/
structure KeepR (a b : MachineData) : Prop where
  r8 : reg b .r8 = reg a .r8
  r9 : reg b .r9 = reg a .r9
  r10 : reg b .r10 = reg a .r10
  rsp : reg b .rsp = reg a .rsp
  saved : Saved a b

theorem KeepR.trans {a b c : MachineData} (h : KeepR a b) (h' : KeepR b c) : KeepR a c :=
  ⟨h'.r8.trans h.r8, h'.r9.trans h.r9, h'.r10.trans h.r10, h'.rsp.trans h.rsp,
    h.saved.trans h'.saved⟩

/-- A block run from `init []` keeping R8, R9, R10 and RSP and writing nothing. -/
theorem KeepR.run0 [Kraken.Labels] {st st' : MachineData} {S' : SState}
    (hm : Match (Env.ofMachine st []) S' st')
    (h8 : S'.reg .r8 = some (.reg .r8)) (h9 : S'.reg .r9 = some (.reg .r9))
    (h10 : S'.reg .r10 = some (.reg .r10)) (hsp : S'.reg .rsp = some (.reg .rsp))
    (hk : keeps (init []) S' = true) : KeepR st st' :=
  ⟨Match.reg_eq (match_nil _) hm rfl h8, Match.reg_eq (match_nil _) hm rfl h9,
    Match.reg_eq (match_nil _) hm rfl h10, Match.reg_eq (match_nil _) hm rfl hsp,
    Match.saved (match_nil _) hm (Env.wf_nil _) rfl hk⟩

/-- The block handed out is `Handed`, the caller giving it `G`, in a state that keeps the
allocation's memory mapped. -/
theorem AllocOk.handed [Kraken.Labels] {B S : Nat} {σ : RtState} {m : MachineData} {d : DataMem} {q : BitVec 64}
    {n : Nat} (h : AllocOk σ m d q n) (hpre : RtPre (wrt B) S σ m) (G : BitVec 64 → Prop)
    {m' : MachineData} (hk : Kept d m'.dmem) :
    Handed S σ (grant σ q n) G m m' q n :=
  ⟨fun i hi => hk _ (h.mapped i hi), h.nowrap, fun i hi => ⟨.inl (h.own i (by omega)), fun ⟨_, h', _⟩ => h' (by
    have := h.nowrap
    unfold NoWrap at this
    simp only [InRange]
    have e : q + BitVec.ofNat 64 i - q = BitVec.ofNat 64 i := by bv_omega
    rw [e, BitVec.toNat_ofNat]
    omega), fun hs => hpre.2.2.2.1 _ hs (h.own i (by omega))⟩⟩

/-- A call that leaves memory as it was leaves the hole alone. -/
theorem holeKept_of_eq {m m' : MachineData} (h : m'.dmem = m.dmem) : HoleKept m m' :=
  fun _ _ hu => by rw [h]; exact hu

/-- A byte unmapped in `d` is in no range mapped in `d`. -/
theorem not_inRange_of_unm {d : DataMem} {a p : BitVec 64} {n : Nat} (hm : Mapped d a n)
    (hu : (d.get? p).isNone) : ¬ InRange a n p := fun hr => by
  have e : a + BitVec.ofNat 64 (p - a).toNat = p := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hm _ hr
  rw [e, Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **The allocation leaves the hole alone**: it changes only mapped bytes (`AllocOk.unm`), and
what follows it to `m'` changes no byte unmapped at `m`. -/
theorem AllocOk.holeKept [Kraken.Labels] {σ : RtState} {m m' : MachineData} {d : DataMem}
    {q : BitVec 64} {n : Nat} (h : AllocOk σ m d q n)
    (hd : ∀ p, (m.dmem.get? p).isNone → m'.dmem.get? p = d.get? p) : HoleKept m m' :=
  fun p _ hu => by rw [hd p hu, h.unm p hu]; exact hu

/-- `AllocOk`'s runtime post. -/
theorem AllocOk.rtPost [Kraken.Labels] {B S : Nat} {σ : RtState} {m m' : MachineData} {q : BitVec 64} {n : Nat}
    (h : AllocOk σ m m'.dmem q n) (hs : Saved m m') (G : BitVec 64 → Prop) :
    RtPost (wrt B) S σ (grant σ q n) G m m' :=
  ⟨savedOff_of_saved hs, h.inv, h.apart, fun p hp => h.same p fun ho => hp (.inl ho), fun _ h' => .inl h'.1, h.got, rfl, rfl⟩

/-- The GOT slots survive a write into the block handed out. -/
theorem AllocOk.got_frame [Kraken.Labels] {σ : RtState} {m : MachineData} {d d' : DataMem}
    {q : BitVec 64} {n : Nat} (hA : AllocOk σ m d q n)
    (h : ∀ p, ¬ InRange q n p → d'.get? p = d.get? p) : GotSlots (grant σ q n) d' :=
  GotSlots.frame hA.got fun l hl i hi =>
    h _ (hA.got.2.1 (q, n) (List.mem_cons.mpr (.inl rfl)) l hl i hi)

/-- A walk with another size, rounded alike, in one of its headers. -/
theorem Walk.resize {d d' : DataMem} {h a x n : Nat} {hs : List Nat} (w : Walk d h a hs) (hh : h < 2 ^ 64) (hx : x + 8 ∈ hs) (hxa : x % 16 = 0)
    (h32 : WordAt d (BitVec.ofNat 64 (x + 8)) 8 32) (hn : 17 ≤ n ∧ n ≤ 24) (hw' : WordAt d' (BitVec.ofNat 64 (x + 8)) 8 n)
    (he : ∀ p : BitVec 64, ¬ (x + 8 ≤ p.toNat ∧ p.toNat < x + 16) → d'.get? p = d.get? p) : Walk d' h a hs := by
  induction w with
  | nil => cases hx
  | @cons a k hs hw hle rest ih =>
    have hr := rest.bounds
    have hak := lt_bumpNext a k
    by_cases hax : a = x
    · subst hax
      obtain rfl : k = 32 := hw.2.symm.trans h32.2
      have e : bumpNext a 32 = bumpNext a n := by unfold bumpNext; omega
      rw [e] at hle rest hr
      refine .cons hw' hle (rest.frame fun p hp => he p ?_)
      have := hp.addr hr hh
      have := lt_bumpNext a n
      omega
    · have hx' : x + 8 ∈ hs := (List.mem_cons.mp hx).resolve_left (by omega)
      have := hr _ hx'
      exact .cons (wnum hw (by omega) fun p p1 p2 => he p (by omega)) hle (ih hx')

/-- **`malloc` hands out the start block of a thread that has started**: 17 to 24 bytes at `v + 336`, whose header gets the new size. -/
theorem reuse_ok [Kraken.Labels] {σ : RtState} {m : MachineData} {d : DataMem} {h v n : Nat} {hs xs : List Nat} (hi : HeapInv σ m.dmem h)
    (hla : LiveApart σ m.dmem) (hg : GotSlots σ m.dmem) (hw : Walk m.dmem h heapStart hs) (hv : WordAt m.dmem thrW 8 v)
    (ht1 : σ.tls = wtls v) (ht2 : σ.thr = wthr v) (hM : Made σ m.dmem h v hs xs)
    (ho : ∀ p, σ.own p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr (xs ++ hs) p)
    (hc : ¬ WordAt m.dmem (BitVec.ofNat 64 (v + 216)) 8 0) (h32 : WordAt m.dmem (BitVec.ofNat 64 (v + 328)) 8 32) (hn : 17 ≤ n ∧ n ≤ 24)
    (hd : WordAt d (BitVec.ofNat 64 (v + 328)) 8 n) (hout : ∀ p : BitVec 64, ¬ (v + 328 ≤ p.toNat ∧ p.toNat < v + 336) → d.get? p = m.dmem.get? p)
    (hk : Kept m.dmem d) : AllocOk σ m d (BitVec.ofNat 64 (v + 336)) n := by
  have hE : heapEnd = 0x20000000 := rfl
  have hS : heapStart = 0x10000010 := rfl
  have hhi := hi.hi
  obtain ⟨m1, m2, m3, m4, m5, c, k, w1, w2, m6, m7, m8, rfl⟩ := hM
  obtain rfl : k = 32 := w2.2.symm.trans h32.2
  obtain ⟨m9, m10⟩ := m8 rfl
  have hB : (BitVec.ofNat 64 (v + 336)).toNat = v + 336 := by rw [BitVec.toNat_ofNat]; omega
  have hbi : ∀ i < 32, (BitVec.ofNat 64 (v + 336) + BitVec.ofNat 64 i).toNat = v + 336 + i := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by omega), hB]
  have hdr : ∀ p : BitVec 64, v + 328 ≤ p.toNat → p.toNat < v + 336 → InHdr hs p := fun p p1 p2 => ⟨_, m4, rgN' ⟨p1, p2⟩ (by omega)⟩
  have hsn : ∀ p : BitVec 64, InHdr hs p → p.toNat < h ∧ (p.toNat < v + 320 ∨ (v + 328 ≤ p.toNat ∧ p.toNat < v + 336) ∨ v + 368 ≤ p.toNat) := fun p ⟨a, ha, hp⟩ => by
    have := hw.bounds a ha
    have := m5 a ha
    have := rgN hp (by omega)
    omega
  have bmp : ∀ p : BitVec 64, InRange bumpW 16 p → p.toNat < 0x10000010 := fun p hp => (rgN (A := 0x10000000) hp (by decide)).2
  have ox : ∀ p : BitVec 64, (v + 216 ≤ p.toNat ∧ p.toNat < v + 224) ∨ (v + 336 ≤ p.toNat ∧ p.toNat < v + 368) → σ.own p := fun p hp =>
    (ho p).2 (.inr (.inr (InHdr.append.2 (.inl ((pieces_iff (by omega)).2 hp)))))
  have oh : ∀ p, InHdr hs p → σ.own p := fun p hp => (ho p).2 (.inr (.inr (InHdr.append.2 (.inr hp))))
  have hni : ∀ p : BitVec 64, InRange (BitVec.ofNat 64 (v + 336)) n p ↔ v + 336 ≤ p.toNat ∧ p.toNat < v + 336 + n := fun p =>
    ⟨fun h => rgN h (by omega), fun h => rgN' h (by omega)⟩
  have hog : ∀ p, (grant σ (BitVec.ofNat 64 (v + 336)) n).own p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr (pieces v n ++ hs) p := by
    intro p
    show (σ.own p ∧ ¬ InRange _ n p ∧ ¬ Pad _ n p) ↔ _
    rw [ho, InHdr.append, InHdr.append, pieces_iff (by omega), pieces_ne (n := n) (by omega) (by omega), hni]
    unfold Pad
    rw [hB]
    constructor
    · rintro ⟨h1 | h1 | h1 | h1, h2, h3⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl (by omega)))
      · exact .inr (.inr (.inr h1))
    · rintro (h1 | h1 | h1 | h1)
      · have := bmp p h1
        exact ⟨.inl h1, by omega, by omega⟩
      · exact ⟨.inr (.inl h1), by omega, by omega⟩
      · exact ⟨.inr (.inr (.inl (.inl h1))), by omega, by omega⟩
      · have := hsn p h1
        exact ⟨.inr (.inr (.inr h1)), by omega, by omega⟩
  have hlv : ∀ b ∈ σ.live, ∀ i < 8, 8 ≤ b.1.toNat → (b.1 - 8#64 + BitVec.ofNat 64 i).toNat = b.1.toNat - 8 + i := fun b _ i hi' hx => by
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hb8 : BitVec.ofNat 64 (v + 336) - 8#64 = BitVec.ofNat 64 (v + 328) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hB]
    simp only [BitVec.toNat_ofNat]
    omega
  have hown : ∀ i < 32, σ.own (BitVec.ofNat 64 (v + 336) + BitVec.ofNat 64 i) := fun i hi' => ox _ (by rw [hbi i hi']; omega)
  have hI : HeapInv (grant σ (BitVec.ofNat 64 (v + 336)) n) d h := by
    refine ⟨wnum (A := 0x10000000) hi.bump (by decide) fun p p1 p2 => hout p (by omega), hi.lo, hi.hi, hi.al,
      fun i hi' => (hog _).2 (.inl (inRange_ofNat hi' (by decide))), fun p p1 p2 => ⟨(hog p).2 (.inr (.inl ⟨p1, p2⟩)), hk _ (hi.free p p1 p2).2⟩,
      fun b hb => ?_, hs, pieces v n, v, hw.resize (by omega) (x := v + 320) m4 (by omega) h32 hn hd fun p hp => hout p (by omega),
      wnum (A := 0x10000008) hv (by decide) fun p p1 p2 => hout p (by omega), ⟨ht1, ht2, .inr ⟨m1, m2, m3, m4, m5, c, n,
        wnum w1 (by omega) fun p p1 p2 => hout p (by omega), hd, m6, fun h0 => absurd (h0 ▸ w1) hc, fun h0 => by omega, rfl⟩⟩, hog⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨by dsimp only; omega, by dsimp only; omega, by rw [hb8]; exact hd, fun i hi' => ?_⟩
      rw [hb8]
      exact (hog _).2 (.inr (.inr (InHdr.append.2 (.inr ⟨_, m4, inRange_ofNat hi' (by decide)⟩))))
    · obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb
      have := m10 b hb
      refine ⟨a1, a2, a3.of_agree fun i hi' => hout _ (by rw [hlv b hb i hi' (by omega)]; omega), fun i hi' => ⟨a4 i hi', ?_, ?_⟩⟩
      · rw [hni, hlv b hb i hi' (by omega)]; omega
      · unfold Pad
        rw [hB, hlv b hb i hi' (by omega)]; omega
  have hne : BitVec.ofNat 64 (v + 336) ≠ 0 := fun h0 => by
    have := congrArg BitVec.toNat h0
    rw [hB] at this
    simp at this
  have hmap : Mapped d (BitVec.ofNat 64 (v + 336)) n := fun i hi' => hk _ (m9 i (by omega))
  refine ⟨⟨h, hI⟩, ⟨fun b hb i hi' ho' => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_, hla.2.1⟩, fun b hb => ?_⟩, fun p hp => hout p fun hh => hp (oh p (hdr p hh.1 hh.2)),
    fun p hu => ?_, hk, hmap, by unfold NoWrap; omega, fun i hi' => hown i (by omega), by rw [hB]; omega, hne,
    ⟨fun l hl => ⟨(hg.1 l hl).1.of_agree fun i hi' => hout _ fun hh => (hg.1 l hl).2.2 i hi' (oh _ (hdr _ hh.1 hh.2)), (hg.1 l hl).2.1,
      fun i hi' h' => (hg.1 l hl).2.2 i hi' h'.1⟩, fun b hb => ?_, hg.2.2⟩⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ho'.2.1 (inRange_ofNat hi' (by omega))
    · exact hla.1 b hb i hi' ho'.1
  · -- A live block over the start block would hold a byte of the runtime's.
    rcases m10 b hb with h1 | h1
    · refine .inr (Classical.byContradiction fun h2 => hla.1 b hb (v + 336 - b.1.toNat) ?_ (ox _ ?_))
      · dsimp only at h2; omega
      · have hnw := (hla.2.2 b hb).2.1
        unfold NoWrap at hnw
        dsimp only at h2
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    · refine .inl ?_
      dsimp only
      omega
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hmap, by unfold NoWrap; dsimp only; omega, hne, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨fun i hi' => hk _ ((hla.2.2 b hb).1 i hi'), (hla.2.2 b hb).2⟩
  · exact hout p fun hh => not_inRange_of_unm h32.1 hu (rgN' ⟨hh.1, hh.2⟩ (by omega))
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact gotApart_of_own hg fun i hi' => hown i (by dsimp only at hi'; omega)
    · exact hg.2.1 b hb

theorem round_toNat (x : BitVec 64) (hx : x.toNat + 15 < 2 ^ 64) :
    (BitVec.ushiftRight (x + 15#64) 4 <<< 4).toNat = (x.toNat + 15) / 16 * 16 := by
  rw [show (x + 15#64).ushiftRight 4 = (x + 15#64) >>> 4 from rfl, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

section
variable [Host] {k B S : Nat}

/-- The heap is full: `libcw_fail` sets RAX to `0` and goes to `libcw_disp`. -/
theorem fail_path (hp : Placed libc k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + off 30))
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + off 26) → KeepR st.data st'.data →
      reg st'.data .rax = 0 → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  run0 hp rfl (by simp [fa0]) e_fa0 (fun _ h => nomatch h) hpc fun st' hm hpc' => by
    simp only [PcOk] at hpc'
    exact cont st' (hpc'.trans (lbl hp (i := 26) rfl))
      (KeepR.run0 hm rfl rfl rfl rfl (by decide)) (hm.regs .rax _ rfl)
      (hm.dmem_eq (Env.wf_nil _) rfl)

/-- **The allocator's core**: it fails only with no room, and it moves the bump word to `bumpNext`. -/
theorem core_room (hp : Placed libc k) {σ : RtState} {m : MachineData} (hpre : RtPre (wrt B) S σ m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + off 23)) (hd : st.data.dmem = m.dmem)
    (hn0 : 0 < (reg st.data .rdi).toNat) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + off 26) ∧
      KeepR st.data st'.data ∧ ((reg st'.data .rax = 0 ∧ st'.data.dmem = m.dmem ∧ ∃ h, HeapInv σ m.dmem h ∧ 0x1fffffe0 < h + (reg st.data .rdi).toNat) ∨
        (AllocOk σ m st'.data.dmem (reg st'.data .rax) (reg st.data .rdi).toNat ∧ ∃ h, HeapInv σ m.dmem h ∧
          HeapInv (grant σ (reg st'.data .rax) (reg st.data .rdi).toNat) st'.data.dmem (bumpNext h (reg st.data .rdi).toNat)))) st := by
  obtain ⟨h, hi⟩ := hpre.2.1
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  let env0 := Env.ofMachine st.data [(bumpW, 8)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd]; exact hi.bump.1,
    by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sBump st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_at (blk hp rfl (by simp [co0])) e_co0 hwf0 (fun _ h => nomatch h) hpc hm0
    fun st1 hm1 hpc1 => ?_
  have hload : env0.load 0 0 8 = BitVec.ofNat 64 h := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, hd, BitVec.add_zero]
    exact hi.bump)
  have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq hwf0 rfl).trans hd
  have hk1 : KeepR st.data st1.data := ⟨Match.reg_eq hm0 hm1 rfl rfl, Match.reg_eq hm0 hm1 rfl rfl,
    Match.reg_eq hm0 hm1 rfl rfl, Match.reg_eq hm0 hm1 rfl rfl,
    Match.saved hm0 hm1 hwf0 rfl (by decide)⟩
  have hrax1 : reg st1.data .rax = BitVec.ofNat 64 h := by
    show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    exact hload
  have hrdi1 : reg st1.data .rdi = reg st.data .rdi := Match.reg_eq hm0 hm1 rfl rfl
  have hpc1 := pc_cond (P := 0x1fffffe0 < h) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, hload]
    simp only [BitVec.toNat_ofNat, decide_eq_decide, Width.bits]
    rw [Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega)])
  rw [nxt (i := 23) rfl] at hpc1
  by_cases hf0 : 0x1fffffe0 < h
  · rw [ite_eq_left hf0, lbl hp (i := 30) rfl] at hpc1
    exact fail_path hp hpc1 fun st' h1 h2 h3 h4 => .done _ ⟨h1, hk1.trans h2, .inl ⟨h3, h4.trans hd1, h, hi, by omega⟩⟩
  rw [ite_eq_right hf0] at hpc1
  refine run0 hp rfl (by simp [co1]) e_co1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
  have hk2 : KeepR st.data st2.data := hk1.trans (KeepR.run0 hm2 rfl rfl rfl rfl (by decide))
  have hrdi2 : reg st2.data .rdi = reg st.data .rdi :=
    (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hrdi1
  have hrax2 : reg st2.data .rax = BitVec.ofNat 64 h :=
    (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hrax1
  have hrcx2 : reg st2.data .rcx = bumpW := by
    show st2.data.regs.get64 .rcx = _
    rw [Match.reg_eq (r := .rcx) (match_nil _) hm2 rfl rfl]
    show st1.data.regs.get64 .rcx = _
    rw [hm1.regs .rcx _ rfl]
    rfl
  have hrdx1 : (st1.data.regs.get64 .rdx).toNat = 0x1fffffe0 - h := by
    rw [hm1.regs .rdx _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hload]
    rw [BitVec.toNat_sub_of_le (by simp; omega)]
    simp
    omega
  have hpc2 := pc_cond (P := 0x1fffffe0 - h < (reg st.data .rdi).toNat) hpc2 (by
    rw [eval_cmp_ult]
    show decide ((st1.data.regs.get64 .rdx).toNat < (reg st1.data .rdi).toNat) = _
    rw [hrdx1, hrdi1])
  by_cases hf1 : 0x1fffffe0 - h < (reg st.data .rdi).toNat
  · rw [ite_eq_left hf1, lbl hp (i := 30) rfl] at hpc2
    exact fail_path hp hpc2 fun st' h1 h2 h3 h4 => .done _ ⟨h1, hk2.trans h2, .inl ⟨h3, h4.trans hd2, h, hi, by omega⟩⟩
  rw [ite_eq_right hf1] at hpc2
  -- The allocation: the block `q = h + 16` of `n` bytes, its header at `h + 8`.
  have hn : h + (reg st.data .rdi).toNat ≤ 0x1fffffe0 := by omega
  let n := (reg st.data .rdi).toNat
  let q : BitVec 64 := BitVec.ofNat 64 (h + 16)
  have hq : q.toNat = h + 16 := by simp only [q, BitVec.toNat_ofNat]; omega
  have hqn : NoWrap q n := by unfold NoWrap; omega
  have hbw : bumpW.toNat = 0x10000000 := rfl
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  let env2 := Env.ofMachine st2.data [(bumpW, 8), (BitVec.ofNat 64 h, 16)]
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd2]; exact hi.bump.1,
      by unfold NoWrap; decide⟩, ⟨fun i hi' => ?_, ?_⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · rw [Env.ofMachine_mem0, hd2]
      simp only at hi'
      have e : (BitVec.ofNat 64 h + BitVec.ofNat 64 i).toNat = h + i := by
        rw [toNat_add_ofNat _ _ (by omega), hhw]
      exact (hi.free _ (by rw [e]; omega) (by rw [e]; show h + i < 0x20000000; omega)).2
    · show (BitVec.ofNat 64 h).toNat + 16 ≤ 2 ^ 64
      omega
    · show bumpW.toNat + 8 ≤ (BitVec.ofNat 64 h).toNat ∨ _
      omega
  have hm2' : Match env2 sCo2 st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq]; exact hrcx2,
     by simp [Sym.eval, Env.base_ofMachine_eq]; exact hrax2, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [co2])) e_co2 hwf2 (fun _ h => nomatch h) hpc2 hm2'
    fun st3 hm3 hpc3 => .done _ ⟨?_, ?_, .inr ?_⟩
  · simp only [PcOk] at hpc3
    rw [hpc3, nxt (i := 25) rfl]
  · exact hk2.trans ⟨Match.reg_eq hm2' hm3 rfl rfl, Match.reg_eq hm2' hm3 rfl rfl,
      Match.reg_eq hm2' hm3 rfl rfl, Match.reg_eq hm2' hm3 rfl rfl,
      Match.saved hm2' hm3 hwf2 rfl (by decide)⟩
  have hrax3 : reg st3.data .rax = q := by
    show st3.data.regs.get64 .rax = _
    rw [hm3.regs .rax _ rfl]
    simp only [Sym.eval, Env.base_ofMachine_eq, env2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, q]
    rw [BitVec.ofNat_add]
    rfl
  rw [hrax3]
  have hk3 : Kept m.dmem st3.data.dmem := fun p hp' => hm3.kept hwf2 p (by rw [Env.ofMachine_mem0, hd2]; exact hp')
  have hrdi2' : (st2.data.regs.get64 .rdi).toNat = n := congrArg BitVec.toNat hrdi2
  have hw0 : WordAt st3.data.dmem bumpW 8 (bumpNext h n) := by
    have hb := hm3.bytesAt_write (r := 0) (o := 0) (n := 8) (b := bumpW) (sz := 8) rfl (by omega)
      (fun i hi' => findWrite_head hi')
    simp only [BitVec.add_zero] at hb
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.base_ofMachine_eq, env2,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      Env.ofMachine_regs]
    rw [show shiftCount Width.W64 4#64 = 4 from rfl, show BitVec.ofInt 64 16 = 16#64 from rfl]
    have hx : (BitVec.ofNat 64 h + 16#64 + st2.data.regs.get64 .rdi).toNat = h + 16 + n := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hhw, hrdi2']
      simp only [BitVec.toNat_ofNat]
      omega
    rw [round_toNat _ (by rw [hx]; omega), hx]
    rfl
  have hq8 : q - 8#64 = BitVec.ofNat 64 h + BitVec.ofNat 64 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hq, toNat_add_ofNat _ _ (by rw [hhw]; omega), hhw]
    simp only [BitVec.toNat_ofNat]
    omega
  have hwH : WordAt st3.data.dmem (q - 8#64) 8 n := by
    have hb := hm3.bytesAt_write (r := 1) (o := 8) (n := 8) (b := BitVec.ofNat 64 h) (sz := 16) rfl
      (by omega) (fun i hi' => by
        rw [findWrite_cons, ite_neg (by simp)]
        exact findWrite_head hi')
    rw [hq8]
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    exact hrdi2'
  have hout : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
      ¬ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → st3.data.dmem.get? p = m.dmem.get? p := by
    intro p h1 h2
    rw [hm3.get?_mem0 hwf2, Env.ofMachine_mem0, hd2]
    rintro ⟨w, hw, b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · cases hb
      exact h1 ⟨by rw [hbw] at hb1; omega, by rw [hbw] at hb2; omega⟩
    · cases hb
      rw [hhw] at hb1 hb2
      exact h2 ⟨by omega, by omega⟩
  have hnotq : ∀ p : BitVec 64, p.toNat < h + 16 ∨ h + 16 + n ≤ p.toNat → ¬ InRange q n p := by
    intro p hp'
    rw [inRange_iff hqn, hq]
    omega
  have hhdr : ∀ x : BitVec 64, ∀ i < 8, 8 ≤ x.toNat →
      (x - 8#64 + BitVec.ofNat 64 i).toNat = x.toNat - 8 + i := by
    intro x i hi' hx
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hfree : ∀ p : BitVec 64, h ≤ p.toNat → p.toNat < 0x20000000 → σ.own p ∧ (m.dmem.get? p).isSome :=
    fun p h1 h2 => hi.free p h1 h2
  have hqi' : ∀ i < max n 1, (q + BitVec.ofNat 64 i).toNat = h + 16 + i := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by omega), hq]
  have hqi : ∀ i < n, (q + BitVec.ofNat 64 i).toNat = h + 16 + i := fun i hi' => hqi' i (by omega)
  have hne : q ≠ 0 := fun h0 => by
    have := congrArg BitVec.toNat h0
    rw [hq] at this
    simp at this
  have hsame3 : SameOutside m.dmem st3.data.dmem σ.own := by
    intro p hp'
    refine hout p (fun ⟨h1, h2⟩ => hp' ?_) (fun ⟨h1, h2⟩ => hp' (hfree p (by omega) (by omega)).1)
    have e : p = bumpW + BitVec.ofNat 64 (p.toNat - 0x10000000) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [hbw]; omega), hbw]
      omega
    rw [e]
    exact hi.ownBump _ (by omega)
  have hmap3 : Mapped st3.data.dmem q n := fun i hi' =>
    hk3 _ (hfree _ (by rw [hqi i hi']; omega) (by rw [hqi i hi']; omega)).2
  have hown3 : ∀ i < max n 1, σ.own (q + BitVec.ofNat 64 i) := fun i hi' =>
    (hfree _ (by rw [hqi' i hi']; omega) (by rw [hqi' i hi']; omega)).1
  have hunm3 : ∀ p, (m.dmem.get? p).isNone → st3.data.dmem.get? p = m.dmem.get? p := by
    intro p hu
    have hns : ¬ (m.dmem.get? p).isSome := fun hs => by
      rw [Option.isNone_iff_eq_none.mp hu] at hs; cases hs
    refine hout p (fun ⟨h1, h2⟩ => hns ?_) (fun ⟨h1, h2⟩ => hns (hfree p (by omega) (by omega)).2)
    have e : p = bumpW + BitVec.ofNat 64 (p.toNat - 0x10000000) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [hbw]; omega), hbw]
      omega
    rw [e]
    exact hi.bump.1 _ (by omega)
  -- What the runtime owns after it: the bump word, the heap from the new bump value on, the headers.
  obtain ⟨hs, xs, v, hwalk, hv, hthr, hown⟩ := hi.owns
  have hhs := all_bounds hwalk hthr
  have hog : ∀ p, (grant σ q n).own p ↔ InRange bumpW 16 p ∨ (bumpNext h n ≤ p.toNat ∧ p.toNat < heapEnd) ∨
      InHdr (xs ++ hs ++ [h + 8]) p :=
    own_grant hi.lo hi.al (by unfold bumpNext; show _ ≤ 0x20000000; omega) hhs hown
  have hhd : ∀ p : BitVec 64, p.toNat < h ∨ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → ¬ InRange q n p ∧ ¬ Pad q n p := by
    intro p hp'
    refine ⟨hnotq p (.inl (by omega)), ?_⟩
    unfold Pad
    rw [hq]
    omega
  have hfr : ∀ p, InHdr (xs ++ hs) p → st3.data.dmem.get? p = m.dmem.get? p := fun p hp' => by
    have := hp'.addr hhs (by omega)
    have h3 : heapStart = 0x10000010 := rfl
    exact hout p (by omega) (by omega)
  have hv3 : WordAt st3.data.dmem thrW 8 v := hv.of_agree fun i hi' => by
    have e : (thrW + BitVec.ofNat 64 i).toNat = 0x10000008 + i := by
      rw [toNat_add_ofNat _ _ (by simp; omega)]; simp
    exact hout _ (by rw [e]; omega) (by rw [e]; omega)
  have hthr3 : Thr (grant σ q n) st3.data.dmem (bumpNext h n) v (hs ++ [h + 8]) xs :=
    (hthr.frame (by omega) hfr).mono (by unfold bumpNext; omega) (by omega) rfl rfl rfl fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr (Nat.le_of_eq hq.symm)
      · exact .inl hb
  have hI : HeapInv (grant σ q n) st3.data.dmem (bumpNext h n) := by
    · refine ⟨hw0, by unfold bumpNext; show 0x10000010 ≤ _; omega,
        by unfold bumpNext; show _ ≤ 0x20000000; omega, by unfold bumpNext; omega,
        fun i hi' => (hog _).2 (.inl ?_), fun p h1 h2 => ?_, fun b hb => ?_,
        ⟨hs ++ [h + 8], xs, v, hwalk.snoc (fun p hp' => hfr p (InHdr.append.2 (.inr hp'))) (by
          rw [hq8, ← BitVec.ofNat_add] at hwH; exact hwH), hv3, hthr3, fun p => by rw [← List.append_assoc]; exact hog p⟩⟩
      · exact inRange_ofNat hi' (by decide)
      · have h2' : p.toNat < 0x20000000 := h2
        have hb' : h ≤ p.toNat := by unfold bumpNext at h1; omega
        exact ⟨(hog p).2 (.inr (.inl ⟨h1, h2⟩)), hk3 _ (hfree p hb' h2').2⟩
      · simp only [grant, List.mem_cons] at hb
        rcases hb with rfl | hb
        · refine ⟨by rw [hq]; show 0x10000010 + 16 ≤ _; omega, by rw [hq]; unfold bumpNext; omega,
            hwH, fun i hi' => ?_⟩
          have e := hhdr q i hi' (by rw [hq]; omega)
          rw [hq] at e
          exact ⟨(hfree _ (by rw [e]; omega) (by rw [e]; omega)).1, hhd _ (.inr (by rw [e]; omega))⟩
        · obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb
          have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
          refine ⟨a1, by unfold bumpNext; omega, a3.of_agree fun i hi' => ?_, fun i hi' => ?_⟩
          · have e := hhdr b.1 i hi' (by omega)
            exact hout _ (by rw [e]; omega) (by rw [e]; omega)
          · have e := hhdr b.1 i hi' (by omega)
            exact ⟨a4 i hi', hhd _ (.inl (by rw [e]; omega))⟩
  refine ⟨⟨⟨bumpNext h n, hI⟩, ?_, hsame3, hunm3, hk3, hmap3, hqn, hown3,
    by rw [hq]; have := hi.al; omega, hne, ?_⟩, h, hi, hI⟩
  · refine ⟨fun b hb i hi' ⟨ho, hn', _⟩ => ?_, List.pairwise_cons.mpr ⟨fun b hb => .inr ?_,
      hpre.2.2.1.2.1⟩, fun b hb => ?_⟩
    · simp only [grant, List.mem_cons] at hb
      rcases hb with rfl | hb
      · apply hn'
        rw [inRange_iff hqn, hqi i hi', hq]
        omega
      · exact hpre.2.2.1.1 b hb i hi' ho
    -- A live block ends below `h`: its byte at `h` would be the runtime's.
    · obtain ⟨-, a2, -, -⟩ := hi.live b hb
      rw [hq]
      refine Classical.byContradiction fun hc => hpre.2.2.1.1 b hb (h - b.1.toNat) (by omega) ?_
      have e : (b.1 + BitVec.ofNat 64 (h - b.1.toNat)).toNat = h := by
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      exact (hfree _ (by rw [e]; exact Nat.le_refl _) (by rw [e]; omega)).1
    · simp only [grant, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨hmap3, hqn, hne, by omega, hn0, by rw [hq]; omega⟩
      · exact ⟨fun i hi' => hk3 _ ((hpre.2.2.1.2.2 b hb).1 i hi'), (hpre.2.2.1.2.2 b hb).2⟩
  · refine gotSlots_post (σ' := grant σ q n) (m' := st3.data) (G := fun _ => False) hpre.2.2.2.2.1 hpre.2.2.2.2.2
      (fun p hp' => hsame3 p fun ho => hp' (.inl ho)) (fun _ _ _ _ h => h) (fun _ h => .inl h.1)
      fun b hb => ?_
    simp only [grant, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact gotApart_of_own hpre.2.2.2.2.1 fun i hi' => hown3 i (by omega)
    · exact hpre.2.2.2.2.1.2.1 b hb

/-- **The allocator's core.** -/
theorem core (hp : Placed libc k) {σ : RtState} {m : MachineData} (hpre : RtPre (wrt B) S σ m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + off 23)) (hd : st.data.dmem = m.dmem)
    (hn0 : 0 < (reg st.data .rdi).toNat) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + off 26) ∧
      KeepR st.data st'.data ∧ ((reg st'.data .rax = 0 ∧ st'.data.dmem = m.dmem) ∨
        AllocOk σ m st'.data.dmem (reg st'.data .rax) (reg st.data .rdi).toNat)) st :=
  (core_room hp hpre hpc hd hn0).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp (fun h => ⟨h.1, h.2.1⟩) And.left⟩

end

end

end ProverAsm.Runtime.LibcWitness
