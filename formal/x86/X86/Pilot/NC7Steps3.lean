module

public import X86.Pilot.NC7Steps2
public import X86.Pilot.AllocZeroed

/-!
# `New_call_7`'s calls to the allocator

A call to `calloc` (nonnull) or `free` from a `CallFrame` over the frame `G`, RSP at `G`: the frame's words kept
(`calloc_step`, `free_step`); after `calloc`, the block (`calloc_blk`).
-/

namespace X86.Pilot.NC7Steps3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2

@[expose] public section

variable [Host] [AllocModel]

/-- The places as numbers: the windows below the frame, the frame's end, the return address. -/
theorem nums {m : MachineData} (hpre : Pre m) :
    (WB m).toNat + WIN = (G m).toNat ∧ (G m).toNat + 41720 ≤ 2 ^ 64 ∧ (G m).toNat + 41712 = (rspOf m).toNat := by
  have h3 : (G m).toNat + 41712 = (rspOf m).toNat := by
    have hg := (geo hpre).1
    have hs := hpre.sp
    omega
  have hn := hpre.fNw
  unfold NoWrap at hn
  have e : (G m).toNat = (WB m).toNat + WIN := by rw [g_wb, toNat_add_ofNat _ _ (by omega)]
  refine ⟨e.symm, ?_, h3⟩
  clear h3
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  simp only [← Nat.add_assoc] at hn
  omega

/-- The callees' window below the frame: data memory at the entry, not wrapping, apart from the registry. -/
theorem win_facts {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (G m - BitVec.ofNat 64 stack) (stack + 8) ∧ NoWrap (G m - BitVec.ofNat 64 stack) (stack + 8) ∧
      Apart (G m - BitVec.ofNat 64 stack) (stack + 8) base size := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have ap := hpre.fR
  have hn := hpre.fNw
  have hm := hpre.fMap
  unfold WIN at e ap hn hm
  have ht : (G m - BitVec.ofNat 64 stack).toNat = (G m).toNat - stack := toNat_below (by omega)
  unfold Apart at ap ⊢
  unfold NoWrap at hn ⊢
  refine ⟨mapped_sub hm hn ?_ ?_, ?_, ?_⟩
  all_goals rw [ht]
  all_goals generalize (G m).toNat = a at *
  all_goals generalize (WB m).toNat = b at *
  all_goals simp only [← Nat.add_assoc] at ap hn ⊢
  all_goals omega

/-- A byte of the frame: data memory, apart from the registry and the callees' window. -/
theorem frame_byte {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o : Nat} (ho : o < 41720) :
    (d.get? (G m + BitVec.ofNat 64 o)).isSome ∧ ¬InRange base size (G m + BitVec.ofNat 64 o) ∧
      ¬InRange (G m - BitVec.ofNat 64 stack) stack (G m + BitVec.ofNat 64 o) := by
  obtain ⟨hmG, -⟩ := mapG hpre hk
  obtain ⟨e, hG, -⟩ := nums hpre
  obtain ⟨-, hwn, -⟩ := win_facts hpre
  have hq : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have ap := hpre.fR
  have hb := base_nw (self := ‹AllocModel›)
  unfold WIN at e ap
  unfold NoWrap at hb hwn
  unfold Apart at ap
  have ht : (G m - BitVec.ofNat 64 stack).toNat = (G m).toNat - stack := toNat_below (by omega)
  refine ⟨hmG o ho, fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff hb, hq] at h
    generalize (G m).toNat = a at *
    generalize (WB m).toNat = b at *
    simp only [← Nat.add_assoc] at ap
    omega
  · rw [inRange_iff (by omega), hq, ht] at h
    omega

/-- A frame word's byte, as `frame_byte`. -/
theorem ws_byte {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o j : Nat}
    (ho : o + 8 ≤ 41720) (hj : j < 8) :
    (d.get? (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome ∧
      ¬InRange base size (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∧
      ¬InRange (G m - BitVec.ofNat 64 stack) stack (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame_byte hpre hk (by omega)

/-- Frame words inside the frame. -/
def InFrame (ws : List (Nat × BitVec 64)) : Prop := ∀ p ∈ ws, p.1 + 8 ≤ 41720

/-- An allocator call's precondition, RSP at the frame's base. -/
theorem callocPre {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = G m)
    (hdf : d.df = false) : CallocPre d := by
  obtain ⟨hm, hn, ha⟩ := win_facts hpre
  obtain ⟨e, -, -⟩ := nums hpre
  have hw : win d = G m - BitVec.ofNat 64 stack := by unfold win; rw [hsp]
  unfold WIN at e
  exact ⟨by rw [hsp]; omega, hw ▸ hm.of_kept hk, hw ▸ hn, hw ▸ ha, hdf⟩

omit [Host] [AllocModel] in
/-- Bytes not data memory are not in a block whose bytes are all data memory. -/
theorem notIn_none {d : DataMem} {p q : BitVec 64} {n : Nat} (hnw : NoWrap p n)
    (h0 : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hq : (d.get? q).isSome) : ¬InRange p n q := by
  intro h
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  have := h0 (q.toNat - p.toNat) (by omega)
  rw [show p + BitVec.ofNat 64 (q.toNat - p.toNat) = q from by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
  rw [this] at hq
  exact absurd hq (by decide)

/-- What a call to the allocator keeps of a frame: bytes that were not data memory, the registry, the window. -/
def AX (d : MachineData) (q : BitVec 64) : Prop :=
  d.dmem.get? q = none ∨ InRange base size q ∨ InRange (win d) stack q

theorem ws_ok {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = G m)
    {ws : List (Nat × BitVec 64)} (hws : InFrame ws) :
    ∀ p ∈ ws, ∀ j < 8, ¬AX d (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj h
  have hw : win d = G m - BitVec.ofNat 64 stack := by unfold win; rw [hsp]
  obtain ⟨h1, h2, h3⟩ := ws_byte hpre hk (hws p hp) hj
  rcases h with h | h | h
  · rw [h] at h1
    exact absurd h1 (by decide)
  · exact h2 h
  · rw [hw] at h
    exact h3 h

/-- **A call to `calloc`** with a nonnull result, RSP at the frame's base: the frame's words kept. -/
theorem calloc_step {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {ws : List (Nat × BitVec 64)} (hpre : Pre m) (hcf : CallFrame m (G m) ws st.data) (hws : InFrame ws)
    (hpc : Stop.Ok env k st (.call "calloc" i))
    (hspec : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) (hsp : rspOf st.data = G m)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + 8#64 →
      MallocKit.NonNull CallocPost st.data st'.data → CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem (AX st.data) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hQ : ∀ d', MallocKit.NonNull CallocPost st.data d' →
      SameOutside st.data.dmem d'.dmem (AX st.data) ∧ Saved st.data d' := fun d' hq => by
    obtain ⟨_, hF, -, -, -, hfr⟩ := hq.1.2.1 hq.2
    refine ⟨hfr.mono fun q h => ?_, hq.1.2.2⟩
    rcases h with h | h | h
    · rcases hs : st.data.dmem.get? q with _ | x
      · exact .inl hs
      · exact absurd h (notIn_none hF.1 hF.2.1 (by rw [hs]; rfl))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  exact CallFrame.step hcf hpc hspec (callocPre hpre hcf.kept hsp (hcf.df.trans hpre.df)) hQ
    (ws_ok hpre hcf.kept hsp hws) fun st' h1 h2 h3 h4 h5 => cont st' h1 (by rw [h2, hsp]) h3 h4 (hQ _ h3).1 h5

omit [Host] in
/-- **After `calloc`**: the block, its bytes zero, fresh, the registry's other entries kept. -/
theorem calloc_blk {m d d' : MachineData} (hk : Kept m.dmem d.dmem) (hq : MallocKit.NonNull CallocPost d d')
    {n : Nat} (hn : (reg d .rdi).toNat * (reg d .rsi).toNat = n) :
    Blk m d'.dmem (reg d' .rax) n ∧ (∀ i < n, d'.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) = some 0) ∧
      Fresh d.dmem d'.dmem (reg d' .rax) n ∧ (∀ q, q ≠ reg d' .rax → live d'.dmem q = live d.dmem q) := by
  obtain ⟨_, hF, hz, -, hadd, -⟩ := hq.1.2.1 hq.2
  rw [hn] at hF hz hadd
  refine ⟨⟨hq.2, hF.1, hF.2.2.1, hF.2.2.2, fun i hi => ?_, hadd.1⟩, hz, hF, hadd.2⟩
  rcases hs : m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) with _ | x
  · rfl
  · have := hk _ (by rw [hs]; rfl)
    rw [hF.2.1 i hi] at this
    exact absurd this (by decide)

/-- `free`'s precondition on a block allocated since the entry, RSP at the frame's base. -/
theorem freePre {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = G m)
    (hdf : d.df = false) {n : Nat} (hb : Blk m d.dmem (reg d .rdi) n) (hn : 0 < n) : FreePre d := by
  obtain ⟨hm, hnw, -⟩ := win_facts hpre
  have hw : win d = G m - BitVec.ofNat 64 stack := by unfold win; rw [hsp]
  have hF : Fresh m.dmem d.dmem (reg d .rdi) n := ⟨hb.nw, hb.fresh, hb.map, hb.rg⟩
  exact ⟨callocPre hpre hk hsp hdf, .inr ⟨n, hb.lv, hb.map, hb.nw, hb.rg,
    hw ▸ AllocZeroed.fresh_apart hF hn hm (by omega) hnw⟩⟩

/-- **A call to `free`** of a block allocated since the entry, RSP at the frame's base: the frame's words kept. -/
theorem free_step {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {ws : List (Nat × BitVec 64)} (hpre : Pre m) (hcf : CallFrame m (G m) ws st.data) (hws : InFrame ws)
    (hpc : Stop.Ok env k st (.call "free" i)) (hspec : Spec (Labels.label "free") FreePre FreePost)
    (hsp : rspOf st.data = G m) {n : Nat} (hb : Blk m st.data.dmem (reg st.data .rdi) n) (hn : 0 < n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + 8#64 →
      CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (reg st.data .rdi) n q ∨ AX st.data q) →
      (∀ q, q ≠ reg st.data .rdi → live st'.data.dmem q = live st.data.dmem q) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  call_leaf hpc hspec (freePre hpre hcf.kept hsp (hcf.df.trans hpre.df) hb hn) fun st' hpc' hsp' hq => by
    obtain ⟨-, -, hl, hfr, hso⟩ := hq.2 n hb.lv hb.ne
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (reg st.data .rdi) n q ∨ AX st.data q) :=
      hfr.mono fun q h => by
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
    have hX : ∀ p ∈ ws, ∀ j < 8,
        ¬(InRange (reg st.data .rdi) n (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
          AX st.data (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := fun p hp j hj h => by
      rcases h with h | h
      · exact notIn_none hb.nw hb.fresh (ws_byte hpre (Kept.refl _) (hws p hp) hj).1 h
      · exact ws_ok hpre hcf.kept hsp hws p hp j hj h
    refine cont st' hpc' (by rw [hsp', hsp]) ⟨hcf.words.keep hf hX, hso.2.2.trans hcf.df, fun q hq0 => ?_⟩ hf hl
      hso.1
    exact hso.2.1 q (notIn_none hb.nw hb.fresh hq0) (hcf.kept q hq0)

end

end X86.Pilot.NC7Steps3
