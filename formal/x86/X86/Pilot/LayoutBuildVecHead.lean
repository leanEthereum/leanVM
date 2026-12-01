module

public import X86.Pilot.LayoutBuildCntDefs
public import X86.Pilot.LayoutBuildGenWalks
public import X86.Pilot.LayoutBuildSplitEnv

/-!
# `cpu::layout::build`: a task's vector, the allocation (`vecHead`)

`LayoutBuildGenWalks.w402` from `AtT j` (region 1 task `j`'s slot in the tasks' vector): the capacity checks and the
empty case refuted (`tw t` is neither large nor zero), `j + 1` at 16, `__rust_alloc(16 tw, 8)` (`TS.alloc`), to its
return (`AtVc`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

theorem shl4 (x : Nat) (hx : x < 2 ^ 60) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x * 2 ^ 4 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 16 * x < 2 ^ 64 by omega)]
  omega

theorem tw_fin : ∀ t : Fin 6, 7 ≤ tw t.val ∧ tw t.val ≤ 92 ∧ skl t.val ≤ twid t.val - skipS t.val ∧
    skipS t.val + skl t.val = skipE t.val ∧ twid t.val ≤ 92 := by
  decide +kernel

section
variable [AllocModel] [XHostV]

/-- The tasks' vector's words before `j`. -/
def TasksB (T : BitVec 64) (vp : Nat → BitVec 64) (w j : Nat) (d : DataMem) : Prop :=
  ∀ i < j, word d (T + BitVec.ofNat 64 (24 * i)) = BitVec.ofNat 64 w ∧
    word d (T + BitVec.ofNat 64 (24 * i + 8)) = vp i ∧ word d (T + BitVec.ofNat 64 (24 * i + 16)) = 0#64

/-- **Task `j`'s buffer allocated** (419): RAX the buffer `v`, RBP the width; `j + 1` at 16. -/
structure AtVc (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (j : Nat) (v : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 419)
  jlt : j < nT m t
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = v
  vnz : v ≠ 0
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = T + BitVec.ofNat 64 (24 * j + 16)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nT m t)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (skl t)
  r13 : reg st.data .r13 = layP m
  rbp : reg st.data .rbp = BitVec.ofNat 64 (tw t)
  ts : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp j (tw t) ++ [(v, 16 * tw t)])
    (LCt m B t T ++ [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t)),
      (80, BitVec.ofNat 64 (twid t - skipS t)), (16, BitVec.ofNat 64 (j + 1))]) (DoneB t) st.data
  tasks : TasksB T vp (tw t) j st.data.dmem

/-- The tasks' vector, owned: its slot `j` mapped, not wrapping, apart from the frame. -/
theorem slot_facts {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d : MachineData} (hT : TS D V m B t Pd pcap xs L done d) {T : BitVec 64} {n : Nat}
    (hx : (T, 24 * n) ∈ xs) {j : Nat} (hj : j < n) :
    Mapped d.dmem (T + BitVec.ofNat 64 (24 * j)) 24 ∧ T.toNat + 24 * n ≤ 2 ^ 64 ∧
      (T + BitVec.ofNat 64 (24 * j)).toNat = T.toNat + 24 * j ∧
      (T.toNat + 24 * n ≤ (B0 m).toNat ∨ (B0 m).toNat + 760 ≤ T.toNat) ∧
      (∀ i < 24 * n, m.dmem.get? (T + BitVec.ofNat 64 i) = none) := by
  obtain ⟨b0m, -, -⟩ := reg0 h
  obtain ⟨-, -, tm, tnw, -, tnone⟩ := (hT.xo (T, 24 * n) (List.mem_cons_of_mem _ hx)).2 (by simp only; omega)
  dsimp only at tm tnw tnone
  have ap := fApart tnone tnw b0m (by omega) (by decide)
  unfold NoWrap at tnw
  unfold Apart at ap
  exact ⟨tm.shift (by omega), tnw, toNat_add_ofNat _ _ (by omega), ap, tnone⟩


/-- A buffer of the turn's words through a step writing the frame's top only. -/
theorem TS.xsFrame {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d d' : MachineData} (hT : TS D V m B t Pd pcap xs L done d)
    (hf : SameOutside d.dmem d'.dmem (InRange (B0 m) 752)) {b : BitVec 64} {nb : Nat} (hb : (b, nb) ∈ xs) :
    ∀ i, 8 * i + 8 ≤ nb →
      word d'.dmem (b + BitVec.ofNat 64 (8 * i)) = word d.dmem (b + BitVec.ofNat 64 (8 * i)) := by
  intro i hi
  have bO := hT.xo (b, nb) (List.mem_cons_of_mem _ hb)
  obtain ⟨-, -, -, bnw, -, -⟩ := bO.2 (by simp only; omega)
  refine bufKeep bnw hf (fun a ha hb' => ?_) i hi
  have := mapAt ((reg0 h).1.mono (by decide)) ha
  rw [bO.none hb'] at this
  exact absurd this (by decide)

/-- A buffer of the turn's words through a nonnull `__rust_alloc` from the frame. -/
theorem TS.xsAlloc {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d d' : MachineData} (hT : TS D V m B t Pd pcap xs L done d) (hsp : rspOf d = R 752 m)
    (hq : NonNull RustAlloc.Post d d') {b : BitVec 64} {nb : Nat} (hb : (b, nb) ∈ xs) :
    ∀ i, 8 * i + 8 ≤ nb →
      word d'.dmem (b + BitVec.ofNat 64 (8 * i)) = word d.dmem (b + BitVec.ofNat 64 (8 * i)) := by
  intro i hi
  have bO := hT.xo (b, nb) (List.mem_cons_of_mem _ hb)
  obtain ⟨-, -, bm, bnw, bg, -⟩ := bO.2 (by simp only; omega)
  obtain ⟨⟨-, hok, -⟩, h0⟩ := hq
  obtain ⟨hF, -, -, hfr⟩ := hok h0
  rw [(rstk h).atCall hsp] at hfr
  refine bufKeep bnw hfr (fun a hx hb' => ?_) i hi
  rcases hx with hx | hx | hx
  · exact RustAlloc.not_fresh hF (mapAt bm hb') hx
  · exact apX bg bnw base_nw hb' hx
  · have hm' := mapAt (h.wMap.mono (by omega)) (wrW h hx)
    rw [bO.none hb'] at hm'
    exact absurd hm' (by decide)

omit [AllocModel] [XHostV] in
/-- `TasksB` through a step keeping the tasks' vector's words. -/
theorem TasksB.keep {T : BitVec 64} {vp : Nat → BitVec 64} {w j n : Nat} {d d' : DataMem} (ht : TasksB T vp w j d)
    (hj : j ≤ n) (hk : ∀ i, 8 * i + 8 ≤ 24 * n →
      word d' (T + BitVec.ofNat 64 (8 * i)) = word d (T + BitVec.ofNat 64 (8 * i))) : TasksB T vp w j d' := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := ht i hi
  have k0 := hk (3 * i) (by omega)
  have k1 := hk (3 * i + 1) (by omega)
  have k2 := hk (3 * i + 2) (by omega)
  rw [show 8 * (3 * i) = 24 * i by omega] at k0
  rw [show 8 * (3 * i + 1) = 24 * i + 8 by omega] at k1
  rw [show 8 * (3 * i + 2) = 24 * i + 16 by omega] at k2
  exact ⟨k0.trans h1, k1.trans h2, k2.trans h3⟩

end

end

end X86.Pilot.LayoutBuild
