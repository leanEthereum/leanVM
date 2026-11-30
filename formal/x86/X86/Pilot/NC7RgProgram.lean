module

public import X86.Pilot.NC7RgTask
public import X86.Pilot.NC7RgReb2
public import X86.Pilot.Reg0Inv
public import X86.Pilot.DispatchAlloc
public import X86.Pilot.NC7ImgProgram

/-!
# `New_call_7`'s pool task keeping the registry, in the program

Each task runs at its own entry `reb m d g` (`NC7RgReb`), whose frame keeps every byte of the head's memory but the
frame, the slots from `g` and the registry; with `taskRg`'s registry effect, every entry at a byte of the head's
memory is kept and the only other entry is the task's output block, so `RegInv` at the head gives it at the next
(`regInv_step`). `newCall7Rg`: `newCall7Img`'s contract with the entry's entries kept (`DispatchAlloc.RegKept`) and
`RegInv` kept, under `PreRI` and the closure apart from the slots.
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps11 X86.Pilot.NC7Round1

@[expose] public section

section
variable [AllocModel]

/-- `RegInv` from a state's: every entry at its bytes kept, every other entry a block of `N` fresh bytes at `oP`,
data memory kept. -/
theorem regInv_step {d d' : DataMem} (hinv : RegInv d) (hk : Kept d d')
    (R1 : ∀ q, (d.get? q).isSome → live d' q = live d q) {oP : BitVec 64}
    (R2 : ∀ q n, live d' q = some n → live d q = some n ∨ q = oP) {N : Nat} (hN : 0 < N)
    (hmap : Mapped d' oP N) (hfr : ∀ i < N, d.get? (oP + BitVec.ofNat 64 i) = none) (hlv : live d' oP = some N) :
    RegInv d' := by
  intro p n hp
  rcases R2 p n hp with h | e
  · obtain ⟨a, b, c⟩ := hinv p n h
    refine ⟨hk p a, fun i hi => hk _ (b i hi), fun q hq hr => ?_⟩
    rw [R1 q (mapped_in b hr)]
    exact c q hq hr
  · subst e
    rw [hlv] at hp
    obtain rfl := Option.some.inj hp
    refine ⟨by have := hmap 0 hN; rwa [BitVec.add_zero] at this, hmap, fun q hq hr => ?_⟩
    cases e : live d' q with
    | none => rfl
    | some n' =>
      rcases R2 q n' e with h | h
      · obtain ⟨a, -, -⟩ := hinv q n' h
        have hq' : q = p + BitVec.ofNat 64 (q - p).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rw [hq', hfr _ hr] at a
        exact absurd a (by decide)
      · exact absurd h hq

variable [XHost]

/-- At a task head: the entry's entries kept, `RegInv` from the entry's. -/
def Rg (m : MachineData) (d : DataMem) : Prop :=
  (∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q) ∧ (RegInv m.dmem → RegInv d)

variable {k : Nat} {m : MachineData}

/-- **A task at the entry**, the registry's invariant carried. -/
theorem taskM (hp : Placed code k) (hR : RoundAll k) (hpre : PreRC m)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) {g : Nat} (st : MachineState)
    (hT : TH k m g st) (hg : Rg m st.data.dmem) :
    Eventually (stepX) (fun st' => (TH k m (g + 1) st' ∨ X593 k m st') ∧ Rg m st'.data.dmem) st := by
  have hd := hd_of hT
  have es := reb_s (m := m) (d := st.data.dmem) (g64 hd)
  have hhi := hT.hi
  refine Eventually.mono (taskRg hp hR (preR_reb hpre hd) hca hfr htr st rfl (th_reb hpre hT))
    fun st' ⟨h, R1, oP, R2⟩ => ?_
  have hDg : Done (reb m st.data.dmem g) g st'.data.dmem :=
    h.elim (fun h => h.done g (by rw [es]; exact Nat.le_refl _) (Nat.lt_succ_self g))
      fun h => h.done g (by rw [es]; exact Nat.le_refl _) (by rw [reb_e]; exact hhi)
  have hkp : Kept st.data.dmem st'.data.dmem := h.elim (fun h => h.cf.kept) fun h => h.cf.kept
  refine ⟨h.elim (fun h => .inl (th_back hpre hT h R1)) fun h => .inr (x593_back hpre hT h R1),
    fun q hq => (R1 q (hT.cf.kept q hq)).trans (hg.1 q hq), fun hi => ?_⟩
  have hinv := hg.2 hi
  have hb := hDg.blk
  have hlp := len_pos hpre.toPre
  have hn : 0 < 8 * lenOf (reb m st.data.dmem g) := by rw [e_len hpre hd]; omega
  have e : word st'.data.dmem (slot (reb m st.data.dmem g) g + BitVec.ofNat 64 8) = oP := by
    rcases R2 _ _ hb.lv with h0 | h0
    · obtain ⟨a, -, -⟩ := hinv _ _ h0
      have hz := hb.fresh 0 hn
      rw [BitVec.add_zero] at hz
      have hz' : st.data.dmem.get? (word st'.data.dmem (slot (reb m st.data.dmem g) g + BitVec.ofNat 64 8)) = none :=
        hz
      rw [hz'] at a
      exact absurd a (by decide)
    · exact h0
  rw [e] at hb
  exact regInv_step hinv hkp R1 R2 hn hb.map hb.fresh hb.lv

/-- **The tasks**, the registry's invariant carried. -/
theorem tasksM (hp : Placed code k) (hR : RoundAll k) (hpre : PreRC m)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) (st : MachineState)
    (h : (∃ g, TH k m g st) ∨ X593 k m st) (hr : Rg m st.data.dmem) :
    Eventually (stepX) (fun st' => X593 k m st' ∧ Rg m st'.data.dmem) st := by
  rcases h with ⟨g, hT⟩ | hX
  · exact Sym.loop (Q := fun st' => X593 k m st' ∧ Rg m st'.data.dmem)
      (fun n s => ∃ g, (TH k m g s ∧ Rg m s.data.dmem) ∧ n = eOf m - g)
      (fun _ s ⟨g, ⟨hT, r⟩, hn⟩ =>
        Eventually.mono (taskM hp hR hpre hca hfr htr s hT r) fun _ ⟨h', r'⟩ => h'.elim
          (fun hT' => .inr ⟨eOf m - (g + 1), by have := hT.hi; have := hT'.hi; omega, g + 1, ⟨hT', r'⟩, rfl⟩)
          fun h' => .inl ⟨h', r'⟩)
      ⟨g, ⟨hT, hr⟩, rfl⟩
  · exact .done _ ⟨hX, hr⟩

/-- **`New_call_7`'s contract with the registry's effect**, its rounds' bodies assumed at every instance. -/
theorem specRg (hp : Placed code k) (hR : RoundAll k)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) :
    Spec (Host.addrOf k) PreRC
      (fun m m' => Post m m' ∧ DispatchAlloc.RegKept m m' ∧ (RegInv m.dmem → RegInv m'.dmem)) := fun m hpre =>
  Eventually.bind (entryRg hp hpre.toPre) fun s0 ⟨h0, l0⟩ =>
    have r0 : Rg m s0.data.dmem := ⟨fun q _ => l0 q, fun hi => Reg0Alloc.regInv_same hi (fun q => l0 q)
      (h0.elim (fun h => h.cf.kept) fun h => h.cf.kept)⟩
    Eventually.bind (tasksM hp hR hpre hca hfr htr s0 (h0.imp (fun h => ⟨_, h⟩) id) r0) fun s1 ⟨h1, r1⟩ =>
      Eventually.mono (exitRg hp hpre.toPre s1 h1) fun s2 ⟨⟨hpc, hsp, hpost⟩, hd⟩ =>
        ⟨hpc, hsp, hpost, fun q hq => by rw [hd]; exact r1.1 q hq, fun hi => by rw [hd]; exact r1.2 hi⟩

end

end

end X86.Pilot.NC7Rg

namespace X86.Pilot

@[expose] public section

/-- One round's body of `New_call_7` in the program, at every instance. -/
theorem nc7RoundAll [XHost] (h : Host.prog = X86.Code.prog) : NC7Rg.RoundAll X86.Code.F.New_call_7.offset :=
  fun I _ hm => @NC7Round1.roundOk_of _ I _ _
    (@NC7Round6.roundA _ I _ (X86.Code.F.New_call_7.placed h) (memset h) _ hm)
    (@NC7RoundB4.roundB _ I _ (X86.Code.F.New_call_7.placed h) (memcpy h) (alongSpecAt h) (transpose64At h) _ hm)

/-- **The Keccak permutation's pool task keeping the registry**: `newCall7Img`'s contract, also every entry of the
registry at a byte of the entry's data memory kept (`DispatchAlloc.RegKept`) and `RegInv` kept, given the closure
apart from the range's slots. -/
theorem newCall7Rg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_7.offset)
      (fun m => NC7Img.PreRI m ∧
        Apart (NC7Inv1.slot m (NC7Inv1.sOf m)) (24 * (NC7Inv1.eOf m - NC7Inv1.sOf m)) (NC7Inv1.clo m) 32)
      (fun m m' => NC7Inv1.Post m m' ∧ DispatchAlloc.RegKept m m' ∧
        (Alloc.RegInv m.dmem → Alloc.RegInv m'.dmem)) :=
  (NC7Rg.specRg (X86.Code.F.New_call_7.placed h) (nc7RoundAll h) hlibc.callocOk hlibc.free (transpose64At h)).pre
    fun _ ⟨hm, hc⟩ => ⟨hm.toOld, hc⟩

end

end X86.Pilot
