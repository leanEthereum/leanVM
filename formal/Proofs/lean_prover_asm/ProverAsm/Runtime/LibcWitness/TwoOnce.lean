module

public import ProverAsm.Runtime.LibcWitness.TwoInv

/-!
# The segments of the job with one `Once`

What each segment of `pairJob` gives, for each allocator and each `Once::call` that meet the contracts (`seg_own`, `seg_open`,
`seg_done`, `seg_value`, `seg_publish`, `seg_ret`), and the same on the witness host (`host_own` to `host_ret`), where `malloc` has room
and gives a block.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

variable [End] [Plc]

/-! ## The runtime at a call -/

omit [End] [Plc] in
theorem scr_iff {m0 : MachineData} {n : Nat} (h : n ≤ (rspOf m0).toNat) (h' : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {q : BitVec 64} :
    scratchRet m0 n q ↔ (rspOf m0).toNat - n ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := by
  have e : (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n := sub_nat h
  unfold scratchRet
  rw [inRange_iff (by rw [e]; omega), e]
  omega

omit [End] [Plc] in
theorem scr0_iff {m0 : MachineData} {n : Nat} (h : n ≤ (rspOf m0).toNat) (h' : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {q : BitVec 64} :
    scratch m0 n q ↔ (rspOf m0).toNat - n ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := by
  have e : (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n := sub_nat h
  unfold scratch
  rw [inRange_iff (by rw [e]; omega), e]
  omega

/-- The shared words are data memory that the runtime does not own, in a claim's view too. -/
theorem view_low {x C} (h : GInv x C) {d : DataMem} (hv : D.View C.mem d) {q : BitVec 64} (hq : q.toNat < 0x10000000) :
    d.get? q = C.mem.get? q ∧ (d.get? q).isSome ∧ ¬ C.gh.rt.own q := by
  have e := (hv q).1 (low_shared hq)
  exact ⟨e, by rw [e]; exact (h.prot q (prot_low hq)).1, (h.prot q (prot_low hq)).2⟩

/-- **The runtime's precondition at a call in a claim**, on `n` bytes of the claim's stack, from a memory that differs from the
shared one in `Local` and in the shared words. -/
theorem rtPre_at {x C} (h : GInv x C) {m1 : MachineData} {n a : Nat} (ha : a < 2)
    (hs : SameOutside C.mem m1.dmem fun q ↦ D.Local q ∨ Zone a q) (hm : ∀ q, D.Local q ∨ Zone a q → (m1.dmem.get? q).isSome)
    (hn : n ≤ (rspOf m1).toNat) (hn' : (rspOf m1).toNat + 8 ≤ 2 ^ 64) (hl : ∀ q, scratchRet m1 n q → D.Local q) :
    RtPre (wrt 64) n C.gh.rt m1 := by
  have hz : ∀ q, D.Local q ∨ Zone a q → ¬ C.gh.rt.own q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
    rintro q (hq | hq)
    · exact ⟨(h.prot q (prot_local hq)).2, fun l hl i hi e ↦ got_shared hl hi (e ▸ hq)⟩
    · have := zoneR ha hq
      exact ⟨(h.prot q (prot_low (by omega))).2, fun l hl i hi e ↦ by have := gotAddr_bounds hl hi; rw [← e] at this; omega⟩
  obtain ⟨h1, h2, h3⟩ := rtAt_frame h.rt hs (fun q hq ↦ ⟨hm q hq, (hz q hq).1⟩) fun l hl i hi hq ↦ (hz _ hq).2 l hl i hi rfl
  exact ⟨⟨hn, hn', fun i hi ↦ hm _ (.inl (hl _ (inRange_ofNat hi (by omega))))⟩, h1, h2, fun q hq ↦ (hz q (.inl (hl q hq))).1, h3,
    fun l hl' i hi hq ↦ got_shared hl' hi (hl _ hq)⟩

/-- What an allocation gives a claim. -/
structure Gave (C : Conf) (x : List Claim × (Nat → BitVec 64)) (w : Nat) (d : DataMem) (m1 m' : MachineData) (σ' : RtState) (t : Nat) : Prop where
  rt : RtAt (wrt 64) σ' m'.dmem
  prot : ∀ q, Prot q → (m'.dmem.get? q).isSome ∧ ¬ σ'.own q
  mem : ∀ q, Prot q → ¬ scratch m1 64 q → m'.dmem.get? q = m1.dmem.get? q
  live : ∀ b ∈ C.gh.rt.live, b ∈ σ'.live
  ok : ∀ a, Ok σ' (upd x.2 t (reg m' .rax) a)
  inj : ∀ a b, a ≠ b → upd x.2 t (reg m' .rax) a = upd x.2 t (reg m' .rax) b → upd x.2 t (reg m' .rax) a = 0
  saved : ∀ g, calleeSaved g = true → m'.regs.get64 g = m1.regs.get64 g
  ghost : GhostStep w C.gh ⟨σ', C.gh.tok, C.gh.gone⟩ d m'.dmem

/-- **An allocation that meets the contract**, from `m1`, which differs from the shared memory in `Local` alone. -/
theorem gave {x C} (h : GInv x C) (w t : Nat) {d : DataMem} {m1 m' : MachineData} (hs : SameOutside C.mem m1.dmem D.Local)
    (hm : ∀ q, D.Local q → (m1.dmem.get? q).isSome) (hk : Kept d m1.dmem) {σ' : RtState} {al : BitVec 64 → Prop}
    (hla : LiveApart C.gh.rt m1.dmem) (hA : Allocated (wrt 64) 64 C.gh.rt σ' m1 m' (reg m' .rax) 64 al) : Gave C x w d m1 m' σ' t := by
  obtain ⟨⟨hsv, hinv, hla', hso, hown, hgot, hthr⟩, hres, -⟩ := hA
  have hprot1 : ∀ q, Prot q → (m1.dmem.get? q).isSome := fun q hq ↦ by
    by_cases hl : D.Local q
    · exact hm q hl
    · rw [hs q hl]; exact (h.prot q hq).1
  have none_some : ∀ {o : Option UInt8}, o.isSome → o.isNone → False := fun {o} h1 h2 ↦ by cases o <;> simp at h1 h2
  have hkeep : ∀ q, (m1.dmem.get? q).isSome → ¬ C.gh.rt.own q → (m'.dmem.get? q).isSome := fun q hq ho ↦ by
    have := hsv.2 q
    exact this (fun hr ↦ hr.elim ho id) hq
  have hlive : ∀ b ∈ C.gh.rt.live, b ∈ σ'.live := fun b hb ↦ by
    rcases hres with ⟨-, h⟩ | ⟨-, -, -, h⟩ <;> rw [h]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  -- The new block is none of the old ones: its first byte was the runtime's or was not mapped.
  have hnew : reg m' .rax ≠ 0 → (reg m' .rax, 64) ∉ C.gh.rt.live := fun hne hin' ↦ by
    obtain ⟨-, ⟨-, -, hb⟩, -, -⟩ := hres.resolve_left fun h ↦ hne h.1
    rcases (hb 0 (by decide)).1 with ho | ho | ho
    · exact hla.1 _ hin' 0 (by show 0 < 64; decide) ho
    · exact none_some ((hla.2.2 _ hin').1 0 (by show 0 < 64; decide)) ho
    · exact ho
  have hin : reg m' .rax ≠ 0 → (reg m' .rax, 64) ∈ σ'.live := fun hne ↦ by
    obtain ⟨-, -, -, e⟩ := hres.resolve_left fun h ↦ hne h.1
    rw [e]; exact List.mem_cons_self
  have hfresh : ∀ a, x.2 a = reg m' .rax → reg m' .rax = 0 := fun a he ↦ Classical.byContradiction fun hne ↦ hnew hne (by
    rw [← he]; exact ((h.ok a).resolve_left fun h0 ↦ hne (he.symm.trans h0)).1)
  refine ⟨⟨hinv, hla', hgot⟩, fun q hq ↦ ⟨hkeep q (hprot1 q hq) (h.prot q hq).2, fun ho ↦ ?_⟩, fun q hq hns ↦ hso q fun ho ↦ ?_, hlive,
    fun a ↦ ?_, fun a b hab he ↦ ?_, hsv.1, ⟨fun q hq hm' ↦ hkeep q (hk q hm') fun ho ↦ hq (.inl ho), fun _ _ ↦ rfl, fun b hb ↦ .inl (hlive b hb),
      fun q ho ↦ ?_, fun b hb hnb q hq ↦ ?_, fun b hb ↦ .inl hb, fun q hq ↦ .inl hq, hthr⟩⟩
  · rcases hown q ho with ho | ho | ho
    · exact (h.prot q hq).2 ho
    · exact none_some (hprot1 q hq) ho
    · exact ho
  · rcases ho with ho | ho | ho | ho
    · exact (h.prot q hq).2 ho
    · exact hns ho
    · exact ho
    · exact none_some (hprot1 q hq) ho
  · by_cases hat : a = t
    · rw [hat, upd_at]
      by_cases hne : reg m' .rax = 0
      · exact .inl hne
      · exact .inr ⟨hin hne, fun h' ↦ hnew hne (h.live _ h')⟩
    · rw [upd_ne hat]
      exact (h.ok a).imp_right fun h ↦ ⟨hlive _ h.1, h.2⟩
  · by_cases hat : a = t
    · have hbt : b ≠ t := fun e ↦ hab (hat.trans e.symm)
      rw [hat, upd_at, upd_ne hbt] at he
      rw [hat, upd_at]
      exact hfresh b he.symm
    · by_cases hbt : b = t
      · rw [upd_ne hat, hbt, upd_at] at he
        rw [upd_ne hat, he]
        exact hfresh a he
      · rw [upd_ne hat, upd_ne hbt] at he
        rw [upd_ne hat]
        exact h.inj a b hab he
  · rcases hown q ho with ho | ho | ho
    · exact .inl ho
    · exact .inr (.inl (by
        cases e : d.get? q with
        | none => rfl
        | some b => exact (none_some (hk q (by rw [e]; rfl)) ho).elim))
    · exact ho.elim
  · rcases hres with ⟨-, e⟩ | ⟨-, ⟨-, -, hh⟩, -, e⟩
    · have hb : b ∈ σ'.live := hb
      exact absurd (e ▸ hb) hnb
    · have hb : b ∈ σ'.live := hb
      rw [e] at hb
      obtain rfl := (List.mem_cons.1 hb).resolve_right hnb
      obtain ⟨i, hi, rfl⟩ := InRange.offset hq
      rcases (hh i hi).1 with ho | ho | ho
      · exact .inl ho
      · exact .inr (.inl (by
          cases e : d.get? (reg m' .rax + BitVec.ofNat 64 i) with
          | none => rfl
          | some b => exact (none_some (hk _ (by rw [e]; rfl)) ho).elim))
      · exact ho.elim

omit [End] [Plc] in
/-- A step that leaves the runtime alone, as a ghost step. -/
theorem ghost_same (w : Nat) (γ : Ghost) {d d' : DataMem} (hk : Kept d d') : GhostStep w γ γ d d' :=
  ⟨fun q _ hm ↦ hk q hm, fun _ _ ↦ rfl, fun _ hb ↦ .inl hb, fun _ ho ↦ .inl ho, fun _ hb hn ↦ absurd hb hn, fun _ hb ↦ .inl hb,
    fun _ hg ↦ .inl hg, rfl, rfl⟩

/-- The common part of a segment that leaves the runtime alone. -/
theorem quiet {x C} (h : GInv x C) {w k : Nat} {r : Running} (hr : C.thr w = some r) {on : Option OnceRun} {st' : MachineState}
    (hs : SameOutside C.mem st'.data.dmem fun q ↦ D.Local q ∨ Zone r.c.start q) (hk : Kept r.st.data.dmem st'.data.dmem)
    (hw : k ≤ 3 → WordAt st'.data.dmem (slot r.c.start) 8 (x.2 r.c.start).toNat) (ho : OnceStep C x r k on st'.data.dmem (x.2 3))
    (hR : ∀ d : DataMem, (∀ q, ¬ D.Local q → d.get? q = st'.data.dmem.get? q) →
      Rung d { r with left := k, st := st', once := on } (x.2 r.c.start) (x.2 3)) :
    Seg C x w r k on st' C.gh x.2 ∧ ∀ q, C.gh.rt.own q → st'.data.dmem.get? q = C.mem.get? q := by
  obtain ⟨-, hrc, hR0⟩ := h.run w r hr
  have ha := h.start_lt hrc
  have hp : ∀ q, D.Local q ∨ Zone r.c.start q → Prot q := fun q hq ↦ hq.elim prot_local fun hq ↦ prot_low (by have := zoneR ha hq; omega)
  have hm : ∀ q, Prot q → (st'.data.dmem.get? q).isSome := fun q hq ↦ hk q (by
    by_cases hl : D.Local q
    · exact (hR0.view q).2 hl
    · rw [(hR0.view q).1 hl]; exact (h.prot q hq).1)
  refine ⟨⟨rtAt_frame h.rt hs (fun q hq ↦ ⟨hm q (hp q hq), (h.prot q (hp q hq)).2⟩) (fun l hl i hi hq ↦ ?_), rfl, rfl,
    fun q hq ↦ ⟨hm q hq, (h.prot q hq).2⟩, fun q _ hl hz ↦ hs q fun hq ↦ hq.elim hl hz, fun _ hb ↦ hb, fun _ _ _ ↦ rfl, fun _ ↦ rfl, h.ok, h.inj,
    hw, ho, hR, ghost_same _ _ hk⟩, fun q hq ↦ hs q fun hz ↦ (h.prot q (hp q hz)).2 hq⟩
  have hb := gotAddr_bounds hl hi
  rcases hq with hq | hq
  · exact got_shared hl hi hq
  · have := zoneR ha hq; omega

/-! ## The segments -/

/-- The addresses of a running claim's stack. -/
theorem Rung.addr {d r p v} (h : Rung d r p v) : 512 ≤ (rspOf r.m0).toNat ∧ (rspOf r.m0).toNat + 8 ≤ 2 ^ 64 ∧
    ∀ q : BitVec 64, (rspOf r.m0).toNat - 512 ≤ q.toNat → q.toNat < (rspOf r.m0).toNat + 8 → D.Local q :=
  ⟨h.stack.1, h.stack.2.1, fun q h1 h2 ↦ .inl (.inl ⟨_, h.stk.1, h.stk.2 q ((scr_iff h.stack.1 h.stack.2.1).2 ⟨h1, h2⟩)⟩)⟩

omit [End] [Plc] in
/-- The task's word, as the code computes it. -/
theorem slot_eq {m0 : MachineData} {a : Nat} (h1 : reg m0 .rdi = 0x9000#64) (h2 : (reg m0 .rsi).toNat = a) :
    reg m0 .rdi + reg m0 .rsi * 8#64 = slot a := by
  rw [h1, slot]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := (reg m0 .rsi).isLt
  rw [BitVec.toNat_mul, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [End] [Plc] in
theorem rg64 {b : BitVec 64} {n : Nat} (h : b.toNat + n ≤ 2 ^ 64) {q : BitVec 64} (hq : InRange b n q) :
    b.toNat ≤ q.toNat ∧ q.toNat < b.toNat + n := (inRange_iff h).1 hq

/-- **The first segment**: to `malloc`'s entry, and what each allocation gives. -/
theorem seg_own {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 5) :
    r.once = none ∧ ∃ m1, (∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop), (∀ q, scratch r.m0 512 q → Wr q) →
        post ⟨m1, Kraken.label! "malloc"⟩ → Eventually (step1In Host.exe Rd Wr) post r.st) ∧
      RtPre (wrt 64) 64 C.gh.rt m1 ∧ reg m1 .rdi = 64#64 ∧ m1.df = false ∧ (∀ q, scratchRet m1 64 q → scratch r.m0 512 q) ∧
      SameOutside C.mem m1.dmem D.Local ∧
      ∀ σ' m' al, rspOf m' = rspOf m1 + 8#64 → Allocated (wrt 64) 64 C.gh.rt σ' m1 m' (reg m' .rax) 64 al → m'.df = false →
        Seg C x w r 4 none ⟨m', retOf m1⟩ ⟨σ', C.gh.tok, C.gh.gone⟩ (upd x.2 r.c.start (reg m' .rax)) := by
  obtain ⟨hw, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨hsp, hsp', hloc⟩ := hR.addr
  obtain ⟨c, m0, left, st, once⟩ := r
  dsimp only at hl hrc hs2 hsp hsp' hloc
  subst hl
  obtain ⟨h1, h2, h3, h4, h4', h5, h6, h7, h8⟩ := hR
  dsimp only at h1 h2 h3 h4 h4' h5 h6 h7 ⊢
  have hent : once = none ∧ st = ⟨{ m0 with dmem := st.data.dmem }, Host.addrOf jobAt⟩ := by
    cases h8 with
    | entry a b c d => exact ⟨b, d⟩
    | back a => have := a.2; simp at this
    | own a | init _ a | value _ a | fin a => simp at a
  obtain ⟨rfl, hst⟩ := hent
  refine ⟨rfl, ?_⟩
  have e32 : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := sub_nat (k := 32) (by omega)
  have e24 : (rspOf m0 - 24#64).toNat = (rspOf m0).toNat - 24 := sub_nat (k := 24) (by omega)
  have e16 : (rspOf m0 - 16#64).toNat = (rspOf m0).toNat - 16 := sub_nat (k := 16) (by omega)
  have hin : ∀ q, InRange (rspOf m0 - 32#64) 32 q → D.Local q := fun q hq ↦ by
    have := rg64 (by omega) hq; exact hloc q (by omega) (by omega)
  obtain ⟨m1, ⟨c1, c2, c3, c4, c5, c6, c7, c7', c8⟩, hrun⟩ := run_pair host_job.1 m0 st.data.dmem (by omega) fun q hq ↦ (h6 q).2 (hin q hq)
  have hsame : SameOutside C.mem m1.dmem D.Local := fun q hq ↦ (c5 q fun hr ↦ hq (hin q hr)).trans ((h6 q).1 hq)
  have hmap : ∀ q, D.Local q → (m1.dmem.get? q).isSome := fun q hq ↦ c6 q ((h6 q).2 hq)
  have r1 : (rspOf m1).toNat = (rspOf m0).toNat - 32 := by rw [c1]; exact e32
  have hscr : ∀ q, scratchRet m1 64 q → D.Local q := fun q hq ↦ by
    have := (scr_iff (by omega) (by omega)).1 hq; exact hloc q (by omega) (by omega)
  have hmz : ∀ q, D.Local q ∨ Zone c.start q → (m1.dmem.get? q).isSome := fun q hq ↦ by
    by_cases hl : D.Local q
    · exact hmap q hl
    · have := zoneR hs2 (hq.resolve_left hl)
      rw [hsame q hl]; exact (h.prot q (prot_low (by omega))).1
  have hpre := rtPre_at h (n := 64) hs2 (fun q hq ↦ hsame q fun hl ↦ hq (.inl hl)) hmz (by omega) (by omega) hscr
  refine ⟨m1, fun Rd Wr post hW hpost ↦ ?_, hpre, c2, c4.trans h5, fun q hq ↦ ?_, hsame, fun σ' m' al hrsp hA hdf ↦ ?_⟩
  · rw [hst]
    exact hrun Rd Wr post (fun q hq ↦ hW q ((scr0_iff hsp hsp').2 (by have := rg64 (by omega) hq; omega))) hpost
  · have := (scr_iff (by omega) (by omega)).1 hq
    exact (scr0_iff hsp hsp').2 (by omega)
  have G := gave h w c.start hsame hmap c6 hpre.2.2.1 hA
  have hoff : ∀ q : BitVec 64, (rspOf m0).toNat - 32 ≤ q.toNat → ¬ scratch m1 64 q := fun q hq hs ↦ by
    have := (scr0_iff (by omega) (by omega)).1 hs; omega
  have hkeep : ∀ (b : BitVec 64) (n : Nat), (rspOf m0).toNat - 32 ≤ b.toNat → b.toNat + n ≤ (rspOf m0).toNat + 8 → ∀ q, InRange b n q →
      m'.dmem.get? q = m1.dmem.get? q := fun b n hb hb' q hq ↦ by
    have := rg64 (by omega) hq
    exact G.mem q (prot_local (hloc q (by omega) (by omega))) (hoff q (by omega))
  have hlow : ∀ q : BitVec 64, q.toNat < 0x10000000 → m'.dmem.get? q = C.mem.get? q := fun q hq ↦
    (G.mem q (prot_low hq) fun hs ↦ low_shared hq (hscr q ((scr_iff (by omega) (by omega)).2 (by
      have := (scr0_iff (by omega) (by omega)).1 hs; omega)))).trans (hsame q (low_shared hq))
  refine ⟨G.rt, rfl, rfl, G.prot, fun q hq hl _ ↦ ?_, G.live, fun b hb _ ↦ upd_ne hb, fun _ ↦ upd_ne (by omega), G.ok, G.inj,
    fun h ↦ absurd h (by decide), .inl ⟨rfl, fun q hq ↦ hlow q ?_, .inl (upd_ne (by omega)), .inl (Nat.le_refl _)⟩, fun d hd ↦ ?_, G.ghost⟩
  · exact (G.mem q hq fun hs ↦ hl (hscr q ((scr_iff (by omega) (by omega)).2 (by
      have := (scr0_iff (by omega) (by omega)).1 hs; omega)))).trans (hsame q hl)
  · rcases hq with hq | hq
    · have := onceR hq; omega
    · have := slotR (by omega) hq; omega
  · refine ⟨h1, h2, h3, h4, h4', h5, fun q ↦ ⟨fun hq ↦ (hd q hq).symm, fun hq ↦ (G.prot q (prot_local hq)).1⟩, fun q hq ↦ ?_,
      .own rfl rfl c8 ?_ ?_ ?_ ?_ (fun g hg ↦ (G.saved g hg).trans (c3 g hg)) hdf⟩
    · replace hq : InRange (rspOf m0) 8 q := hq
      refine (hkeep (rspOf m0) 8 (by omega) (by omega) q hq).trans ((c5 q fun h' ↦ ?_).trans (h7 q hq))
      have := rg64 (by omega) hq
      have := rg64 (by omega) h'
      omega
    · show rspOf m' = _
      rw [hrsp, c1]; bv_omega
    · exact (upd_at x.2 c.start (reg m' .rax)).symm
    · rw [← slot_eq h1 h2]
      exact c7.of_agree fun i hi ↦ hkeep _ 8 (by omega) (by omega) _ (inRange_ofNat hi (by decide))
    · rw [← h1]
      exact c7'.of_agree fun i hi ↦ hkeep _ 8 (by omega) (by omega) _ (inRange_ofNat hi (by decide))

/-- What `Once::call`'s entry has, of a claim entered at `m0` that got the pointer `p`. -/
structure Asks {C : Conf} (m0 : MachineData) (a : Nat) (p : BitVec 64) (d : DataMem) (m3 : MachineData) : Prop where
  rsp : rspOf m3 = rspOf m0 - 32#64
  rdi : reg m3 .rdi = onceW
  rsi : reg m3 .rsi = 0x9000#64
  rdx : reg m3 .rdx + 32#64 = 0x9040#64
  saved : ∀ g, calleeSaved g = true → m3.regs.get64 g = m0.regs.get64 g
  df : m3.df = false
  same : SameOutside C.mem m3.dmem fun q ↦ D.Local q ∨ InRange (slot a) 8 q
  kept : Kept d m3.dmem
  word : WordAt m3.dmem (slot a) 8 p.toNat
  ret : retOf m3 = Host.addrOf (jobAt + 12)
  back : ∀ q, InRange (rspOf m0) 8 q → m3.dmem.get? q = m0.dmem.get? q

/-- **The second segment**: the claim stores its pointer and comes to `Once::call`'s entry. -/
theorem seg_ask {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 4) :
    r.once = none ∧ ∃ m3, Asks (C := C) r.m0 r.c.start (x.2 r.c.start) r.st.data.dmem m3 ∧
      ∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop), (∀ q, scratch r.m0 512 q → Rd q ∧ Wr q) →
        (∀ q, InRange (slot r.c.start) 8 q → Wr q) → post ⟨m3, Kraken.label! onceCallLabel⟩ →
        Eventually (step1In Host.exe Rd Wr) post r.st := by
  obtain ⟨hw, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨hsp, hsp', hloc⟩ := hR.addr
  obtain ⟨c, m0, left, st, once⟩ := r
  dsimp only at hl hrc hs2 hsp hsp' hloc
  subst hl
  obtain ⟨h1, h2, h3, h4, h4', h5, h6, h7, h8⟩ := hR
  dsimp only at h1 h2 h3 h4 h4' h5 h6 h7 ⊢
  have hent : once = none ∧ st.pc = Host.addrOf (jobAt + 6) ∧ rspOf st.data = rspOf m0 - 24#64 ∧ reg st.data .rax = x.2 c.start ∧
      WordAt st.data.dmem (rspOf m0 - 24#64) 8 (slot c.start).toNat ∧ WordAt st.data.dmem (rspOf m0 - 16#64) 8 (0x9000#64).toNat ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false := by
    cases h8 with
    | own a b c d e f g i j => exact ⟨b, c, d, e, f, g, i, j⟩
    | back a => have := a.2; simp at this
    | entry a | init _ a | value _ a | fin a => simp at a
  obtain ⟨rfl, d1, d2, d3, d4, d5, d6, d7⟩ := hent
  refine ⟨rfl, ?_⟩
  have e32 : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := sub_nat (k := 32) (by omega)
  have hsl : (slot c.start).toNat = 0x9000 + 8 * c.start := by rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have low : ∀ q : BitVec 64, D.Local q → 0x10000000 ≤ q.toNat := fun q hq ↦ by have := loc hq; omega
  have hz : 0x10000000 + 512 ≤ (rspOf m0).toNat := by
    have := low (rspOf m0 - BitVec.ofNat 64 512) (hloc _ (by rw [sub_nat hsp]) (by rw [sub_nat hsp]; omega))
    rw [sub_nat hsp] at this; omega
  have hdis : ∀ q, InRange (rspOf m0 - 32#64) 32 q → ¬ InRange (slot c.start) 8 q := fun q hq hq' ↦ by
    have := rg64 (by omega) hq; have := slotR (by omega) hq'; omega
  obtain ⟨m3, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩, hrun⟩ := run_once host_job.1 (m2 := st.data) (r := rspOf m0) (a := slot c.start)
    (p := 0x9000#64) (by omega) d2 d4 d5
    (fun i hi ↦ (view_low h h6 (by have := slotR (by omega) (inRange_ofNat (a := slot c.start) hi (by decide)); omega)).2.1)
    (by unfold NoWrap; omega)
    (fun i hi ↦ (h6 _).2 (by have := rg64 (by omega) (inRange_ofNat (a := rspOf m0 - 32#64) hi (by decide)); exact hloc _ (by omega) (by omega)))
    hdis
  refine ⟨m3, ⟨e1, e2.trans (by decide), e3, by rw [e4]; decide, fun g hg ↦ (e5 g hg).trans (d6 g hg), e6.trans d7, fun q hq ↦ ?_, e8, ?_, e10,
    fun q hq ↦ ?_⟩, fun Rd Wr post hS hW hpost ↦ ?_⟩
  · refine (e7 q fun hr ↦ ?_).trans ((h6 q).1 fun hl ↦ hq (.inl hl))
    rcases hr with hr | hr
    · exact hq (.inr hr)
    · have := rg64 (by omega) hr
      exact hq (.inl (hloc q (by omega) (by omega)))
  · rw [← d3]; exact e9
  · have h0 := rg64 (by omega) hq
    refine (e7 q fun hr ↦ ?_).trans (h7 q hq)
    rcases hr with hr | hr
    · have := slotR (by omega) hr; omega
    · have := rg64 (by omega) hr; omega
  · obtain ⟨sd, spc⟩ := st
    dsimp only at d1 hrun ⊢
    subst d1
    exact hrun Rd Wr post (fun q hq ↦ hS q ((scr0_iff hsp hsp').2 (by have := rg64 (by omega) hq; omega))) hW hpost

/-- `Once::call`'s precondition there, on 128 bytes for the closure. -/
theorem once_pre {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) {m3 : MachineData}
    (hA : Asks (C := C) r.m0 r.c.start (x.2 r.c.start) r.st.data.dmem m3) (hw : WordAt m3.dmem onceW 4 3 ∨ WordAt m3.dmem onceW 4 0) :
    OncePre (wrt 64) 128 C.gh.rt (Host.addrOf initAt) m3 ∧ (∀ q, scratchRet m3 (128 + onceFrame) q → scratch r.m0 512 q) := by
  obtain ⟨-, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨hsp, hsp', hloc⟩ := hR.addr
  have e32 : (rspOf m3).toNat = (rspOf r.m0).toNat - 32 := by rw [hA.rsp]; exact sub_nat (k := 32) (by omega)
  have hscr : ∀ q, scratchRet m3 (128 + onceFrame) q → scratch r.m0 512 q := fun q hq ↦ by
    have := (scr_iff (by unfold onceFrame; omega) (by omega)).1 hq
    unfold onceFrame at this
    exact (scr0_iff hsp hsp').2 (by omega)
  have hl : ∀ q, scratchRet m3 (128 + onceFrame) q → D.Local q := fun q hq ↦ by
    have := (scr0_iff hsp hsp').1 (hscr q hq); exact hloc q (by omega) (by omega)
  have hmap : ∀ q, D.Local q ∨ Zone r.c.start q → (m3.dmem.get? q).isSome := fun q hq ↦ hA.kept q (by
    rcases hq with hq | hq
    · exact (hR.view q).2 hq
    · exact (view_low h hR.view (by have := zoneR hs2 hq; omega)).2.1)
  have hpre := rtPre_at h (n := 128 + onceFrame) hs2 (fun q hq ↦ hA.same q fun hz ↦ hq (hz.imp_right .inl)) hmap (by unfold onceFrame; omega) (by omega) hl
  refine ⟨⟨hpre, hA.df, by have := hR.mod; omega, by rw [hA.rdi]; exact hw, by rw [hA.rdi]; unfold NoWrap; decide, fun p hp ↦ ?_, ?_, ?_, ?_, fun p hp ↦ ?_, ⟨?_, ?_, fun i hi hs ↦ ?_⟩, ?_⟩, hscr⟩
  · rw [hA.rdi] at hp
    have := onceR hp
    exact ⟨(h.prot p (prot_low (by omega))).2, fun hs ↦ low_shared (by omega) (hl p hs)⟩
  · rw [hA.rdi]
    intro l hl i hi hq
    have := onceR hq
    have := gotAddr_bounds hl hi
    omega
  · rw [hA.rdx]
    have hc : WordAt mem 0x9040#64 8 0x500000 := code_mem
    have e : (Host.addrOf initAt).toBitVec.toNat = 0x500000 := by rw [host_job.2.2.2]; decide
    rw [e]
    refine hc.of_agree fun i hi ↦ ?_
    have hq := rg (A := 0x9040) (n := 8) (inRange_ofNat (a := 0x9040#64) hi (by decide)) (by decide)
    refine (hA.same _ fun hz ↦ ?_).trans (h.same _ (prot_low (by omega)) (low_shared (by omega)) (by omega))
    rcases hz with hz | hz
    · exact low_shared (by omega) hz
    · have := slotR (by omega) hz; omega
  · rw [hA.rdx]; unfold NoWrap; decide
  · rw [hA.rdx] at hp
    have h0 := rg (A := 0x9040) (n := 8) hp (by decide)
    refine ⟨fun hs ↦ low_shared (by omega) (hl p hs), fun h' ↦ ?_⟩
    rw [hA.rdi] at h'
    have := onceR h'
    omega
  · rw [host_errnoGot]
    intro i hi
    have h0 := rg (A := 0xA068) (n := 8) (inRange_ofNat (a := 0xA068#64) hi (by decide)) (by decide)
    exact hA.kept _ (view_low h hR.view (by omega)).2.1
  · rw [host_errnoGot]; unfold NoWrap; decide
  · rw [host_errnoGot] at hs
    have h0 := rg (A := 0xA068) (n := 8) (inRange_ofNat (a := 0xA068#64) hi (by decide)) (by decide)
    exact low_shared (by omega) (hl _ hs)
  · rw [host_errnoGot, hA.rdi]; unfold Apart; decide

/-- The rest of a claim's record at `Once::call`'s return. -/
theorem rung_back {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 3) {st' : MachineState}
    {p v : BitVec 64} (hm : ∀ q, D.Local q → (st'.data.dmem.get? q).isSome) (hpc : st'.pc = Host.addrOf (jobAt + 12))
    (hsp : rspOf st'.data = rspOf r.m0 - 24#64) (hs : ∀ g, calleeSaved g = true → st'.data.regs.get64 g = r.m0.regs.get64 g)
    (hdf : st'.data.df = false) (hb : ∀ q, InRange (rspOf r.m0) 8 q → st'.data.dmem.get? q = r.m0.dmem.get? q) (d : DataMem)
    (hd : ∀ q, ¬ D.Local q → d.get? q = st'.data.dmem.get? q) : Rung d { r with left := k, st := st', once := none } p v := by
  obtain ⟨-, -, hR⟩ := h.run w r hr
  exact ⟨hR.rdi, hR.rsi, hR.stack, hR.stk, hR.mod, hR.df, fun q ↦ ⟨fun hq ↦ (hd q hq).symm, hm q⟩, hb, .back hk rfl hpc hsp hs hdf⟩

/-- **The call opens**: from the word INCOMPLETE, any entry of the closure that `Once::call`'s contract allows. -/
theorem seg_open {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (ho : r.once = none) {m3 : MachineData}
    (hA : Asks (C := C) r.m0 r.c.start (x.2 r.c.start) r.st.data.dmem m3) (hw : WordAt C.mem onceW 4 3) {m1 : MachineData}
    (hcb : OnceCallback (wrt 64) 128 C.gh.rt m3 m1) (h1 : OnceRunning m1.dmem onceW) :
    Seg C x w r 3 (some ⟨128, m3, m1⟩) ⟨m1, Host.addrOf initAt⟩ C.gh x.2 ∧
      ∀ q, C.gh.rt.own q → m1.dmem.get? q = C.mem.get? q := by
  obtain ⟨-, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨hsp, hsp', hloc⟩ := hR.addr
  obtain ⟨⟨j, hj, c1⟩, c2, c3, c4, c5, c6, -⟩ := hcb
  unfold onceFrame at hj
  have e32 : (rspOf m3).toNat = (rspOf r.m0).toNat - 32 := by rw [hA.rsp]; exact sub_nat (k := 32) (by omega)
  have ho3 : InRange (reg m3 .rdi) 4 = InRange onceW 4 := by rw [hA.rdi]
  have hfr : ∀ p, onceFrameAt m3 p → (rspOf m3).toNat - 112 ≤ p.toNat ∧ p.toNat < (rspOf m3).toNat := fun p hp ↦ by
    unfold onceFrameAt onceFrame at hp
    have e := sub_nat (a := rspOf m3) (k := 112) (by omega)
    have := rg64 (by omega) hp
    omega
  have hO : Open r.m0 ⟨128, m3, m1⟩ := ⟨rfl, hA.rsp, hA.rdi, hA.ret, hA.saved, ⟨j, hj, c1⟩, c2⟩
  have hv0 : x.2 3 = 0 := by
    rcases h.once with ⟨-, t, -⟩ | ⟨t, -⟩ | ⟨t, -⟩
    · exact t
    · exact (running_ne t hw (.inr rfl)).elim
    · exact (word_ne t hw (by decide)).elim
  have hk : Kept r.st.data.dmem m1.dmem := fun q hq ↦ c5 q (hA.kept q hq)
  refine quiet h hr (fun q hq ↦ ?_) hk (fun _ ↦ hA.word.of_agree fun i hi ↦ c6 _ ?_) (.inr (.inl ⟨ho, by simp, hw, h1⟩)) fun d hd ↦ ?_
  · refine (c6 q fun hz ↦ ?_).trans (hA.same q fun hz ↦ hq (hz.imp_right .inl))
    rcases hz with hz | hz
    · have := hfr q hz; exact hq (.inl (hloc q (by omega) (by omega)))
    · rw [ho3] at hz; exact hq (.inr (.inr (.inl hz)))
  · have hq := slotR (a := r.c.start) (by omega) (inRange_ofNat (a := slot r.c.start) hi (by decide))
    rintro (hz | hz)
    · have := hfr _ hz
      exact low_shared (q := slot r.c.start + BitVec.ofNat 64 i) (by omega) (hloc _ (by omega) (by omega))
    · rw [ho3] at hz; have := onceR hz; omega
  · refine ⟨hR.rdi, hR.rsi, hR.stack, hR.stk, hR.mod, hR.df, fun q ↦ ⟨fun hq ↦ (hd q hq).symm, fun hq ↦ hk q ((hR.view q).2 hq)⟩, fun q hq ↦ ?_,
      .init ⟨128, m3, m1⟩ rfl rfl hO hv0 rfl rfl (c3.trans hA.rsi) (fun _ _ ↦ rfl) c4 fun _ _ ↦ rfl⟩
    replace hq : InRange (rspOf r.m0) 8 q := hq
    have h0 := rg64 (by omega) hq
    refine (c6 q fun hz ↦ ?_).trans (hA.back q hq)
    rcases hz with hz | hz
    · have := hfr q hz; omega
    · rw [ho3] at hz; have := onceR hz
      exact low_shared (by omega) (hloc q (by omega) (by omega))

/-- **The word COMPLETE**: `Once::call` returns at once. -/
theorem seg_done {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (ho : r.once = none) {m3 : MachineData}
    (hA : Asks (C := C) r.m0 r.c.start (x.2 r.c.start) r.st.data.dmem m3) (hw : WordAt C.mem onceW 4 0) {st' : MachineState}
    (hpc : st'.pc = retOf m3) (hsp3 : rspOf st'.data = rspOf m3 + 8#64) (hs : ∀ g, calleeSaved g = true → st'.data.regs.get64 g = m3.regs.get64 g)
    (hdf : st'.data.df = false) (hk : Kept m3.dmem st'.data.dmem) (hso : SameOutside m3.dmem st'.data.dmem (scratch m3 (128 + onceFrame))) :
    Seg C x w r 3 none st' C.gh x.2 ∧ ∀ q, C.gh.rt.own q → st'.data.dmem.get? q = C.mem.get? q := by
  obtain ⟨-, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨hsp, hsp', hloc⟩ := hR.addr
  have e32 : (rspOf m3).toNat = (rspOf r.m0).toNat - 32 := by rw [hA.rsp]; exact sub_nat (k := 32) (by omega)
  have hscr : ∀ q, scratch m3 (128 + onceFrame) q → (rspOf r.m0).toNat - 512 ≤ q.toNat ∧ q.toNat < (rspOf r.m0).toNat - 32 := fun q hq ↦ by
    have := (scr0_iff (by unfold onceFrame; omega) (by omega)).1 hq
    unfold onceFrame at this; omega
  have hlow : ∀ q : BitVec 64, q.toNat < 0x10000000 → st'.data.dmem.get? q = m3.dmem.get? q := fun q hq ↦ hso q fun hs ↦ by
    have := hscr q hs; exact low_shared hq (hloc q (by omega) (by omega))
  refine quiet h hr (fun q hq ↦ ?_) (fun q hq ↦ hk q (hA.kept q hq)) (fun _ ↦ hA.word.of_agree fun i hi ↦ hlow _ ?_)
    (.inl ⟨ho.symm, fun q hq ↦ ?_, .inl rfl, .inr (.inr hw)⟩) (rung_back h hr (by decide) (fun q hq ↦ hk q (hA.kept q ((hR.view q).2 hq)))
      (hpc.trans hA.ret) ?_ (fun g hg ↦ (hs g hg).trans (hA.saved g hg)) hdf fun q hq ↦ ?_)
  · refine (hso q fun hz ↦ ?_).trans (hA.same q fun hz ↦ hq (hz.imp_right .inl))
    have := hscr q hz; exact hq (.inl (hloc q (by omega) (by omega)))
  · have := slotR (a := r.c.start) (by omega) (inRange_ofNat (a := slot r.c.start) hi (by decide)); omega
  · have hr' : 0x9010 ≤ q.toNat ∧ q.toNat < 0x9020 := by
      rcases hq with hq | hq
      · have := onceR hq; omega
      · have := slotR (by omega) hq; omega
    refine (hlow q (by omega)).trans (hA.same q fun hz ↦ ?_)
    rcases hz with hz | hz
    · exact low_shared (by omega) hz
    · have := slotR (by omega) hz; omega
  · rw [hsp3, hA.rsp]; bv_omega
  · have h0 := rg64 (by omega) hq
    exact (hso q fun hz ↦ by have := hscr q hz; omega).trans (hA.back q hq)

/-- **The closure to `malloc`'s entry**, and what each allocation gives. -/
theorem seg_value {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 3) {o : OnceRun} (ho : r.once = some o) :
    ∃ m1, (∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop), (∀ q, scratch r.m0 512 q → Wr q) →
        post ⟨m1, Kraken.label! "malloc"⟩ → Eventually (step1In Host.exe Rd Wr) post r.st) ∧
      RtPre (wrt 64) 64 C.gh.rt m1 ∧ reg m1 .rdi = 64#64 ∧ m1.df = false ∧ (∀ q, scratchRet m1 64 q → scratch r.m0 512 q) ∧
      SameOutside C.mem m1.dmem D.Local ∧
      ∀ σ' m' al, rspOf m' = rspOf m1 + 8#64 → Allocated (wrt 64) 64 C.gh.rt σ' m1 m' (reg m' .rax) 64 al → m'.df = false →
        Seg C x w r 2 (some o) ⟨m', retOf m1⟩ ⟨σ', C.gh.tok, C.gh.gone⟩ (upd x.2 3 (reg m' .rax)) := by
  obtain ⟨hw, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨hsp, hsp', hloc⟩ := hR.addr
  obtain ⟨c, m0, left, st, once⟩ := r
  dsimp only at hl hrc hs2 hsp hsp' hloc ho
  subst hl ho
  obtain ⟨h1, h2, h3, h4, h4', h5, h6, h7, h8⟩ := hR
  dsimp only at h1 h2 h3 h4 h4' h5 h6 h7 ⊢
  have hent : Open m0 o ∧ st.pc = Host.addrOf initAt ∧ rspOf st.data = rspOf o.m1 ∧ reg st.data .rdi = 0x9000#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = o.m1.regs.get64 g) ∧ st.data.df = false ∧ Frame o st.data.dmem := by
    cases h8 with
    | init o' a b c' d e f g i j k => obtain rfl := Option.some.inj b; exact ⟨c', e, f, g, i, j, k⟩
    | back _ b => cases b
    | entry a | own a | value _ a | fin a => simp at a
  obtain ⟨hO, d1, d2, d3, d4, d5, d6⟩ := hent
  obtain ⟨a1, a2, a3, a4⟩ := hO.addr hsp
  have hsp1 : (rspOf st.data).toNat = (rspOf o.m1).toNat := by rw [d2]
  have e16 : (rspOf st.data - 16#64).toNat = (rspOf o.m1).toNat - 16 := by rw [sub_nat (k := 16) (by omega), hsp1]
  have hin : ∀ q, InRange (rspOf st.data - 16#64) 16 q → (rspOf o.m1).toNat - 16 ≤ q.toNat ∧ q.toNat < (rspOf o.m1).toNat := fun q hq ↦ by
    have := rg64 (by omega) hq; omega
  obtain ⟨m1, ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩, hrun⟩ := run_init host_job.2.2.1 st.data (by omega) fun q hq ↦ (h6 q).2 (by
    have := hin q hq; exact hloc q (by omega) (by omega))
  have hsame : SameOutside C.mem m1.dmem D.Local := fun q hq ↦ (c5 q fun hr ↦ hq (by
    have := hin q hr; exact hloc q (by omega) (by omega))).trans ((h6 q).1 hq)
  have hmap : ∀ q, D.Local q → (m1.dmem.get? q).isSome := fun q hq ↦ c6 q ((h6 q).2 hq)
  have r1 : (rspOf m1).toNat = (rspOf o.m1).toNat - 16 := by rw [c1]; exact e16
  have hscr : ∀ q, scratchRet m1 64 q → D.Local q := fun q hq ↦ by
    have := (scr_iff (by omega) (by omega)).1 hq; exact hloc q (by omega) (by omega)
  have hmz : ∀ q, D.Local q ∨ Zone c.start q → (m1.dmem.get? q).isSome := fun q hq ↦ by
    by_cases hl : D.Local q
    · exact hmap q hl
    · have := zoneR hs2 (hq.resolve_left hl)
      rw [hsame q hl]; exact (h.prot q (prot_low (by omega))).1
  have hpre := rtPre_at h (n := 64) hs2 (fun q hq ↦ hsame q fun hl ↦ hq (.inl hl)) hmz (by omega) (by omega) hscr
  refine ⟨m1, fun Rd Wr post hW hpost ↦ ?_, hpre, c2, c4.trans d5, fun q hq ↦ ?_, hsame, fun σ' m' al hrsp hA hdf ↦ ?_⟩
  · obtain ⟨sd, spc⟩ := st
    dsimp only at d1 hrun hin ⊢
    subst d1
    exact hrun Rd Wr post (fun q hq ↦ hW q ((scr0_iff hsp hsp').2 (by have := hin q hq; omega))) hpost
  · have := (scr_iff (by omega) (by omega)).1 hq
    exact (scr0_iff hsp hsp').2 (by omega)
  have G := gave h w 3 hsame hmap c6 hpre.2.2.1 hA
  have hoff : ∀ q : BitVec 64, (rspOf o.m1).toNat - 16 ≤ q.toNat → ¬ scratch m1 64 q := fun q hq hs ↦ by
    have := (scr0_iff (by omega) (by omega)).1 hs; omega
  have hkeep : ∀ q : BitVec 64, (rspOf o.m1).toNat - 16 ≤ q.toNat → q.toNat < (rspOf m0).toNat + 8 → m'.dmem.get? q = m1.dmem.get? q :=
    fun q hq hq' ↦ G.mem q (prot_local (hloc q (by omega) hq')) (hoff q hq)
  have hlow : ∀ q : BitVec 64, q.toNat < 0x10000000 → m'.dmem.get? q = C.mem.get? q := fun q hq ↦
    (G.mem q (prot_low hq) fun hs ↦ low_shared hq (hscr q ((scr_iff (by omega) (by omega)).2 (by
      have := (scr0_iff (by omega) (by omega)).1 hs; omega)))).trans (hsame q (low_shared hq))
  have hsw : WordAt C.mem (slot c.start) 8 (x.2 c.start).toNat := (h.done c hrc).resolve_right fun ⟨v, r', e1, e2, e3⟩ ↦ by
    by_cases hv : v = w
    · rw [hv, hr] at e1
      obtain rfl := Option.some.inj e1
      simp at e3
    · exact h.dist v w r' _ hv e1 hr e2
  refine ⟨G.rt, rfl, rfl, G.prot, fun q hq hl _ ↦ ?_, G.live, fun b _ hb ↦ upd_ne hb, (fun h ↦ nomatch h), G.ok, G.inj, fun _ ↦ ?_,
    .inl ⟨rfl, fun q hq ↦ hlow q ?_, .inr (by simp), .inr (.inl (Nat.le_refl _))⟩, fun d hd ↦ ?_, G.ghost⟩
  · exact (G.mem q hq fun hs ↦ hl (hscr q ((scr_iff (by omega) (by omega)).2 (by
      have := (scr0_iff (by omega) (by omega)).1 hs; omega)))).trans (hsame q hl)
  · show WordAt m'.dmem (slot c.start) 8 (upd x.2 3 (reg m' .rax) c.start).toNat
    rw [upd_ne (show c.start ≠ 3 by omega)]
    exact hsw.of_agree fun i hi ↦ hlow _ (by have := slotR (a := c.start) (by omega) (inRange_ofNat (a := slot c.start) hi (by decide)); omega)
  · rcases hq with hq | hq
    · have := onceR hq; omega
    · have := slotR (by omega) hq; omega
  · refine ⟨h1, h2, h3, h4, h4', h5, fun q ↦ ⟨fun hq ↦ (hd q hq).symm, fun hq ↦ (G.prot q (prot_local hq)).1⟩, fun q hq ↦ ?_,
      .value o rfl rfl hO c8 ?_ (upd_at x.2 3 (reg m' .rax)).symm ?_ (fun g hg ↦ (G.saved g hg).trans ((c3 g hg).trans (d4 g hg))) hdf fun q hq ↦ ?_⟩
    · replace hq : InRange (rspOf m0) 8 q := hq
      have h0 := rg64 (by omega) hq
      exact (hkeep q (by omega) (by omega)).trans ((c5 q fun h' ↦ by have := hin q h'; omega).trans (h7 q hq))
    · show rspOf m' = _
      rw [hrsp, c1, d2]; bv_omega
    · have e8 : (rspOf o.m1 - 8#64).toNat = (rspOf o.m1).toNat - 8 := sub_nat (k := 8) (by omega)
      have e3 : reg st.data .rdi + 24#64 = slot 3 := by rw [d3]; decide
      rw [d2, e3] at c7
      exact c7.of_agree fun i hi ↦ hkeep _ (by have := rg64 (by omega) (inRange_ofNat (a := rspOf o.m1 - 8#64) hi (by decide)); omega)
        (by have := rg64 (by omega) (inRange_ofNat (a := rspOf o.m1 - 8#64) hi (by decide)); omega)
    · have h0 := rg64 (by omega) hq
      exact (hkeep q (by omega) (by omega)).trans ((c5 q fun h' ↦ by have := hin q h'; omega).trans (d6 q hq))

/-- What the closure's return has. -/
structure Publish (C : Conf) (o : OnceRun) (d : DataMem) (v : BitVec 64) (m2 : MachineData) : Prop where
  rsp : rspOf m2 = rspOf o.m1 + 8#64
  saved : ∀ g, calleeSaved g = true → m2.regs.get64 g = o.m1.regs.get64 g
  df : m2.df = false
  frame : Frame o m2.dmem
  same : SameOutside C.mem m2.dmem fun q ↦ D.Local q ∨ InRange (slot 3) 8 q
  kept : Kept d m2.dmem
  word : WordAt m2.dmem (slot 3) 8 v.toNat

/-- **The closure stores its pointer and returns.** -/
theorem seg_init {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 2) {o : OnceRun} (ho : r.once = some o) :
    ∃ m2, Publish C o r.st.data.dmem (x.2 3) m2 ∧ (∀ q, InRange (rspOf r.m0) 8 q → m2.dmem.get? q = r.m0.dmem.get? q) ∧
      ∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop), (∀ q, scratch r.m0 512 q → Rd q) → (∀ q, InRange (slot 3) 8 q → Wr q) →
        post ⟨m2, retOf o.m1⟩ → Eventually (step1In Host.exe Rd Wr) post r.st := by
  obtain ⟨hw, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨hsp, hsp', hloc⟩ := hR.addr
  obtain ⟨c, m0, left, st, once⟩ := r
  dsimp only at hl hrc hs2 hsp hsp' hloc ho
  subst hl ho
  obtain ⟨h1, h2, h3, h4, h4', h5, h6, h7, h8⟩ := hR
  dsimp only at h1 h2 h3 h4 h4' h5 h6 h7 ⊢
  have hent : Open m0 o ∧ st.pc = Host.addrOf (initAt + 5) ∧ rspOf st.data = rspOf o.m1 - 8#64 ∧ reg st.data .rax = x.2 3 ∧
      WordAt st.data.dmem (rspOf o.m1 - 8#64) 8 (slot 3).toNat ∧ (∀ g, calleeSaved g = true → st.data.regs.get64 g = o.m1.regs.get64 g) ∧
      st.data.df = false ∧ Frame o st.data.dmem := by
    cases h8 with
    | value o' a b c' d e f g i j k => obtain rfl := Option.some.inj b; exact ⟨c', d, e, f, g, i, j, k⟩
    | back _ b => cases b
    | entry a | own a | init _ a | fin a => simp at a
  obtain ⟨hO, d1, d2, d3, d4, d5, d6, d7⟩ := hent
  obtain ⟨a1, a2, a3, a4⟩ := hO.addr hsp
  have e8 : (rspOf o.m1 - 8#64).toNat = (rspOf o.m1).toNat - 8 := sub_nat (k := 8) (by omega)
  have low : 0x10000000 + 512 ≤ (rspOf m0).toNat := by
    have := loc (hloc (rspOf m0 - BitVec.ofNat 64 512) (by rw [sub_nat hsp]) (by rw [sub_nat hsp]; omega))
    rw [sub_nat hsp] at this; omega
  have hra : retOf { st.data with regs := st.data.regs.set64 .rsp (rspOf o.m1) } = retOf o.m1 := retOf_congr rfl fun q hq ↦ d7 q (by
    rw [inRange_iff (by omega)]
    have := rg64 (by omega) hq; omega)
  have hs3 : ∀ q, InRange (slot 3) 8 q → 0x9018 ≤ q.toNat ∧ q.toNat < 0x9020 := fun q hq ↦ by have := slotR (by omega) hq; omega
  obtain ⟨m2, ⟨e1, e2, e3⟩, e4, hrun⟩ := run_value host_job.2.2.1 (m2 := st.data) (r := rspOf o.m1) (a := slot 3) (by omega) (by omega) d2 d4 hra
    (fun i hi ↦ (view_low h h6 (by have := hs3 _ (inRange_ofNat hi (by decide)); omega)).2.1) (by unfold NoWrap; decide)
    (fun i hi ↦ (h6 _).2 (by have := rg64 (by omega) (inRange_ofNat (a := rspOf o.m1) hi (by decide)); exact hloc _ (by omega) (by omega)))
    fun q hq hq' ↦ by have := rg64 (by omega) hq; have := hs3 q hq'; omega
  have hout : ∀ q, ¬ InRange (slot 3) 8 q → m2.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by rw [e4]; exact put_out hq
  refine ⟨m2, ⟨e1, fun g hg ↦ (e2 g hg).trans (d5 g hg), e3.trans d6, fun q hq ↦ ?_, fun q hq ↦ ?_, by rw [e4]; exact put_kept _ _ _, ?_⟩, fun q hq ↦ ?_,
    fun Rd Wr post hRd hWr hpost ↦ ?_⟩
  · have := rg64 (by omega) hq
    exact (hout q fun h' ↦ by have := hs3 q h'; omega).trans (d7 q hq)
  · exact (hout q fun h' ↦ hq (.inr h')).trans ((h6 q).1 fun h' ↦ hq (.inl h'))
  · rw [e4, show reg st.data .rax = x.2 3 from d3]; exact put_word _ _ _
  · have := rg64 (by omega) hq
    exact (hout q fun h' ↦ by have := hs3 q h'; omega).trans (h7 q hq)
  · obtain ⟨sd, spc⟩ := st
    dsimp only at d1 hrun ⊢
    subst d1
    exact hrun Rd Wr post (fun q hq ↦ hRd q ((scr0_iff hsp hsp').2 (by have := rg64 (by omega) hq; omega))) hWr hpost

/-- The word is RUNNING while a call is open. -/
theorem open_running {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (ho : r.once ≠ none) : OnceRunning C.mem onceW := by
  rcases h.once with ⟨-, -, t, -⟩ | ⟨t, -⟩ | ⟨-, -, t⟩
  · exact absurd (t w r hr) ho
  · exact t
  · exact absurd (t w r hr) ho

/-- **The publication**: any return of `Once::call` that its contract allows, the word COMPLETE. -/
theorem seg_publish {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 2) {o : OnceRun} (ho : r.once = some o)
    {m2 : MachineData} (hP : Publish C o r.st.data.dmem (x.2 3) m2) (hb : ∀ q, InRange (rspOf r.m0) 8 q → m2.dmem.get? q = r.m0.dmem.get? q)
    {st' : MachineState} (hpc : st'.pc = retOf o.m) (hsp3 : rspOf st'.data = rspOf o.m + 8#64)
    (hs : ∀ g, calleeSaved g = true → st'.data.regs.get64 g = o.m.regs.get64 g) (hdf : st'.data.df = false) (hk : Kept m2.dmem st'.data.dmem)
    (hw0 : WordAt st'.data.dmem onceW 4 0) (hso : SameOutside m2.dmem st'.data.dmem fun p ↦ InRange onceW 4 p ∨ scratch o.m (128 + onceFrame) p) :
    Seg C x w r 1 none st' C.gh x.2 ∧ ∀ q, C.gh.rt.own q → st'.data.dmem.get? q = C.mem.get? q := by
  obtain ⟨-, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨hsp, hsp', hloc⟩ := hR.addr
  have hO : Open r.m0 o := by
    have h8 := hR.at_
    cases h8 with
    | value o' a b c' => obtain rfl := Option.some.inj (ho.symm.trans b); exact c'
    | back _ b => rw [ho] at b; cases b
    | entry a | own a | init _ a | fin a => omega
  obtain ⟨a1, a2, a3, a4⟩ := hO.addr hsp
  have hscr : ∀ q, scratch o.m (128 + onceFrame) q → (rspOf r.m0).toNat - 512 ≤ q.toNat ∧ q.toNat < (rspOf r.m0).toNat - 32 := fun q hq ↦ by
    have := (scr0_iff (by unfold onceFrame; omega) (by omega)).1 hq
    unfold onceFrame at this; omega
  have hout : ∀ q, (0x9000 ≤ q.toNat ∧ q.toNat < 0x9010) ∨ (0x9018 ≤ q.toNat ∧ q.toNat < 0x9020) → st'.data.dmem.get? q = m2.dmem.get? q :=
    fun q hq ↦ hso q fun hz ↦ by
      rcases hz with hz | hz
      · have := onceR hz; omega
      · have := hscr q hz; exact low_shared (by omega) (hloc q (by omega) (by omega))
  have hsw : WordAt C.mem (slot r.c.start) 8 (x.2 r.c.start).toNat := (h.done r.c hrc).resolve_right fun ⟨v, r', e1, e2, e3⟩ ↦ by
    by_cases hv : v = w
    · rw [hv, hr] at e1
      obtain rfl := Option.some.inj e1
      omega
    · exact h.dist v w r' _ hv e1 hr e2
  have hk' : Kept r.st.data.dmem st'.data.dmem := fun q hq ↦ hk q (hP.kept q hq)
  refine quiet h hr (fun q hq ↦ ?_) hk' (fun _ ↦ hsw.of_agree fun i hi ↦ ?_)
    (.inr (.inr ⟨by rw [ho]; simp, rfl, hw0, hP.word.of_agree fun i hi ↦ hout _ ?_⟩))
    (rung_back h hr (by decide) (fun q hq ↦ hk' q ((hR.view q).2 hq)) (hpc.trans hO.ret) ?_ (fun g hg ↦ (hs g hg).trans (hO.saved g hg)) hdf fun q hq ↦ ?_)
  · refine (hso q fun hz ↦ ?_).trans (hP.same q fun hz ↦ hq (hz.imp_right fun h ↦ .inr (.inr h)))
    rcases hz with hz | hz
    · exact hq (.inr (.inr (.inl hz)))
    · have := hscr q hz; exact hq (.inl (hloc q (by omega) (by omega)))
  · have h0 := slotR (a := r.c.start) (by omega) (inRange_ofNat (a := slot r.c.start) hi (by decide))
    refine (hout _ (by omega)).trans (hP.same _ fun hz ↦ ?_)
    rcases hz with hz | hz
    · exact low_shared (by omega) hz
    · have := slotR (by omega) hz; omega
  · have h0 := slotR (a := 3) (by omega) (inRange_ofNat (a := slot 3) hi (by decide)); omega
  · rw [hsp3, hO.rsp]; bv_omega
  · have h0 := rg64 (by omega) hq
    refine (hso q fun hz ↦ ?_).trans (hb q hq)
    rcases hz with hz | hz
    · have := onceR hz; exact low_shared (q := q) (by omega) (hloc q (by omega) (by omega))
    · have := hscr q hz; omega

/-- **A cut** after `Once::call`'s return. -/
theorem seg_cut {x C} (h : GInv x C) {w k : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = k + 1) (hk : 1 ≤ k ∧ k ≤ 3) (ho : r.once = none)
    (hb : r.left ≤ 3) : Seg C x w r k none r.st C.gh x.2 ∧ ∀ q, C.gh.rt.own q → r.st.data.dmem.get? q = C.mem.get? q := by
  obtain ⟨-, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  have h8 : r.st.pc = Host.addrOf (jobAt + 12) ∧ rspOf r.st.data = rspOf r.m0 - 24#64 ∧
      (∀ g, calleeSaved g = true → r.st.data.regs.get64 g = r.m0.regs.get64 g) ∧ r.st.data.df = false := by
    have h8 := hR.at_
    cases h8 with
    | back a b c d e f => exact ⟨c, d, e, f⟩
    | init o a b => rw [ho] at b; cases b
    | value o a b => rw [ho] at b; cases b
    | entry a | own a | fin a => omega
  have hsw : WordAt C.mem (slot r.c.start) 8 (x.2 r.c.start).toNat := (h.done r.c hrc).resolve_right fun ⟨v, r', e1, e2, e3⟩ ↦ by
    by_cases hv : v = w
    · rw [hv, hr] at e1
      obtain rfl := Option.some.inj e1
      omega
    · exact h.dist v w r' _ hv e1 hr e2
  have hv : ∀ q : BitVec 64, q.toNat < 0x10000000 → r.st.data.dmem.get? q = C.mem.get? q := fun q hq ↦ (hR.view q).1 (low_shared hq)
  refine quiet h hr (fun q hq ↦ (hR.view q).1 fun hl ↦ hq (.inl hl)) (fun _ hq ↦ hq)
    (fun _ ↦ hsw.of_agree fun i hi ↦ hv _ (by have := slotR (a := r.c.start) (by omega) (inRange_ofNat (a := slot r.c.start) hi (by decide)); omega))
    (.inl ⟨ho.symm, fun q hq ↦ hv q (hq.elim (fun h ↦ by have := onceR h; omega) fun h ↦ by have := slotR (by omega) h; omega), .inl rfl, .inr (.inl hb)⟩)
    (rung_back h hr hk (fun q hq ↦ (hR.view q).2 hq) h8.1 h8.2.1 h8.2.2.1 h8.2.2.2 hR.ret)

/-- **The claim's return.** -/
theorem seg_ret {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 1) :
    r.once = none ∧ ∃ m3, (∀ (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop), (∀ q, scratchRet r.m0 512 q → Rd q) → post ⟨m3, retOf r.m0⟩ →
        Eventually (step1In Host.exe Rd Wr) post r.st) ∧
      Seg C x w r 0 none ⟨m3, retOf r.m0⟩ C.gh x.2 ∧ ∀ q, C.gh.rt.own q → m3.dmem.get? q = C.mem.get? q := by
  obtain ⟨-, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨hsp, hsp', hloc⟩ := hR.addr
  have h8 : r.once = none ∧ r.st.pc = Host.addrOf (jobAt + 12) ∧ rspOf r.st.data = rspOf r.m0 - 24#64 ∧
      (∀ g, calleeSaved g = true → r.st.data.regs.get64 g = r.m0.regs.get64 g) ∧ r.st.data.df = false := by
    have h8 := hR.at_
    cases h8 with
    | back a b c d e f => exact ⟨b, c, d, e, f⟩
    | entry a | own a | init _ a | value _ a | fin a => omega
  obtain ⟨ho, d1, d2, d3, d4⟩ := h8
  refine ⟨ho, ?_⟩
  obtain ⟨m3, ⟨e1, e2, e3⟩, e4, hrun⟩ := run_ret host_job.1 (m2 := r.st.data) (r := rspOf r.m0) (ra := retOf r.m0) hsp' d2 (retOf_congr (m := r.m0) rfl hR.ret)
    fun i hi ↦ (hR.view _).2 (by have := rg64 (by omega) (inRange_ofNat (a := rspOf r.m0) hi (by decide)); exact hloc _ (by omega) (by omega))
  have hsw : WordAt C.mem (slot r.c.start) 8 (x.2 r.c.start).toNat := (h.done r.c hrc).resolve_right fun ⟨v, r', e1, e2, e3⟩ ↦ by
    by_cases hv : v = w
    · rw [hv, hr] at e1
      obtain rfl := Option.some.inj e1
      omega
    · exact h.dist v w r' _ hv e1 hr e2
  have hv : ∀ q : BitVec 64, q.toNat < 0x10000000 → m3.dmem.get? q = C.mem.get? q := fun q hq ↦ by rw [e4]; exact (hR.view q).1 (low_shared hq)
  refine ⟨m3, fun Rd Wr post hRd hpost ↦ ?_, quiet h hr (fun q hq ↦ by rw [e4]; exact (hR.view q).1 fun hl ↦ hq (.inl hl)) (fun q hq ↦ by rw [e4]; exact hq)
    (fun _ ↦ hsw.of_agree fun i hi ↦ hv _ (by have := slotR (a := r.c.start) (by omega) (inRange_ofNat (a := slot r.c.start) hi (by decide)); omega))
    (.inl ⟨ho.symm, fun q hq ↦ hv q (hq.elim (fun h ↦ by have := onceR h; omega) fun h ↦ by have := slotR (by omega) h; omega), .inl rfl,
      .inr (.inl (by omega))⟩) fun d hd ↦ ⟨hR.rdi, hR.rsi, hR.stack, hR.stk, hR.mod, hR.df, fun q ↦ ⟨fun hq ↦ (hd q hq).symm, fun hq ↦ ?_⟩, fun q hq ↦ ?_,
        .fin rfl rfl rfl e1 (fun g hg ↦ (e2 g hg).trans (d3 g hg)) (e3.trans d4)⟩⟩
  · obtain ⟨c, m0, left, ⟨sd, spc⟩, once⟩ := r
    dsimp only at d1 hrun hRd hsp hsp' hpost ⊢
    subst d1
    exact hrun Rd Wr post (fun q hq ↦ hRd q ((scr_iff hsp hsp').2 (by have := rg64 (by omega) hq; omega))) hpost
  · show (m3.dmem.get? q).isSome
    rw [e4]; exact (hR.view q).2 hq
  · show m3.dmem.get? q = _
    rw [e4]; exact hR.ret q hq

end ProverAsm.Runtime.LibcWitness.Two

end
