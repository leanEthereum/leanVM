module

public import X86.Pilot.ReadOwnF

/-!
# `Mem::read` under `AtO`: the slot carved

`stepG`: the empty walk from `cG` to `cD` (`AtO.next`), the reads' slot `ptr + 4 len` a new region dirty whole, carved
from the block (bytes not data memory at the erased entry, in no region).
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

theorem mul4 (l : Nat) : BitVec.ofNat 64 l * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * l) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

variable [AllocModel]

/-- `cG`'s facts with other ghosts and equal memory. -/
theorem FGd.congr {m : MachineData} {g g' : Nat → BitVec 64} {d d' : MachineData} {dA : DataMem}
    (h : FGd m g d dA) (e18 : g' 18 = g 18) (e20 : g' 20 = g 20) (e24 : g' 24 = g 24) (e25 : g' 25 = g 25)
    (hd : d'.dmem = d.dmem) : FGd m g' d' dA := by
  obtain ⟨af, cell, v0, v1, nw, sb, r⟩ := h
  refine ⟨af, by rw [e18]; exact cell, by rw [e24, e18]; exact v0, by rw [e25, e18]; exact v1, by rw [e18]; exact nw,
    by rw [hd, e18]; exact sb, ?_⟩
  rw [hd]
  exact ⟨r.len, by rw [e20]; exact r.g20, r.lt, r.cok, r.p0, r.live, r.map, r.nw, r.gA, r.el,
    fun q hq => ⟨(r.fr q hq).1, by unfold rgs; rw [e18]; exact (r.fr q hq).2⟩⟩

variable [XHostV] {k : Nat}

theorem cg_regs {m : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hG : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG P g st) : cG.regions g = rgs m g := by
  show [(g 17, 56), (g 5, 144), (g 18, 21)] = _
  rw [show g 17 = rspOf m - BitVec.ofNat 64 48 from hG.fixed.base_eq, show g 5 = MOf m from hG.fixed.regs .rdi]
  rfl

omit [XHostV] in
/-- The slot's place: a block byte, past the elements. -/
theorem slot_in {m : MachineData} {g : Nat → BitVec 64} {d : DataMem} (R : Room m g d) :
    ∀ i < 4, InRange (ptrAt d (RV m)) (capAt d (RV m) * 4)
      (ptrAt d (RV m) + BitVec.ofNat 64 (4 * lenAt m.dmem (RV m)) + BitVec.ofNat 64 i) := by
  have hlt := R.lt
  have hnw := R.nw
  unfold NoWrap at hnw
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, off_in (by omega)]
  omega

/-- **The slot is new**: data memory, apart from `cG`'s regions (it is a block byte in none), the window (not data
memory at the erased entry) and the registry. -/
theorem slotFresh {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} {d' : MachineData}
    (hG : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG m) g st) {dA : DataMem} (hF : FGd m g st.data dA)
    (hk : Kept st.data.dmem d'.dmem) {g' : Nat → BitVec 64}
    (hdregs : cD.regions g' = rgs m g ++
      [(ptrAt st.data.dmem (RV m) + BitVec.ofNat 64 (4 * lenAt m.dmem (RV m)), 4)]) :
    Fresh2 (m0' m) d' (allocO (m0' m) 48 328) cD g' 3 := by
  have hreg := cg_regs hG
  have R := hF.room
  have hw := allocWin' (m := m) hpre
  have hlt := R.lt
  have hsl := slot_in R
  have hsame : ∀ r < 3, (cD.regions g')[r]? = (cG.regions g)[r]? := by
    intro r hr
    rw [hdregs, ← hreg, List.getElem?_append_left (by rw [hreg]; simp [rgs]; omega)]
  intro r hr b n hb
  have hb3 : (cD.regions g')[3]? =
      some (ptrAt st.data.dmem (RV m) + BitVec.ofNat 64 (4 * lenAt m.dmem (RV m)), 4) := by rw [hdregs]; rfl
  have hr3 : r = 3 := by
    rcases Nat.lt_or_ge r 4 with h | h
    · omega
    · exact (none_from (B := cD) (g := g') h hb).elim
  subst hr3
  rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨(R.map.shift (by omega)).of_kept hk, R.nw.shift (by omega) (by decide), fun r2 b2 n2 hne hb2 => ?_,
    fun o ho => ?_, fun h => (List.not_mem_nil h).elim⟩
  · have hr2 : r2 < 3 := by
      rcases Nat.lt_or_ge r2 4 with h | h
      · omega
      · exact (none_from (B := cD) (g := g') h hb2).elim
    rw [hsame r2 hr2] at hb2
    have hmem := List.mem_of_getElem? hb2
    rw [hreg] at hmem
    have hn2 : 0 < n2 := by
      simp only [rgs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      omega
    have hb2' : (rgs m g)[r2]? = some (b2, n2) := by rw [← hreg]; exact hb2
    exact (apart_of_out (hG.wf.noWrap r2 b2 n2 hb2) hn2 (by decide) fun i hi hin =>
      (R.fr _ (hsl i hi)).2 ⟨r2, b2, n2, hb2', hin⟩).symm
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · refine (apart_of_out (hw.onw _ List.mem_cons_self) (by have := hw.sp; omega) (by decide)
        fun i hi hin => ?_).symm
      obtain ⟨hj, he⟩ := inRange_eq hin
      have := hw.map _ hj
      rw [he, (R.fr _ (hsl i hi)).1] at this
      cases this
    · exact apart_in R.gA R.nw (by omega) (by decide)

/-- The edge's ghosts: kept, the slot at `adr`. -/
theorem gG {m : MachineData} {g : Nat → BitVec 64} {st : MachineState}
    (hG : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG m) g st) {dA : DataMem} (hF : FGd m g st.data dA) :
    let g' := At2.g' σD cG cD wG.S0 (cG.envAt k g st.data)
    g' 5 = g 5 ∧ g' 17 = g 17 ∧ g' 18 = g 18 ∧ g' 20 = g 20 ∧ g' 24 = g 24 ∧ g' 25 = g 25 ∧
      g' 23 = ptrAt st.data.dmem (RV m) + BitVec.ofNat 64 (4 * lenAt m.dmem (RV m)) := by
  intro g'
  have ev : ∀ j, g' j = (sv σG j).eval (cG.envAt k g st.data) := fun _ => rfl
  have hR1 : (cG.regions g)[1]? = some (MOf m, 144) := by rw [cg_regs hG]; rfl
  have hMm : Mapped st.data.dmem (MOf m) 144 := fun i hi => hG.wf.mapped 1 _ _ hR1 i hi
  have l112 : (cG.envAt k g st.data).load 1 112 8 = ptrAt st.data.dmem (RV m) := by
    refine (load_eq (off := 112) hR1 hMm (by decide)).trans ?_
    unfold PushKit.ptrAt RV
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨by rw [ev, infG5]; rfl, by rw [ev, infG17]; rfl, by rw [ev, infG18]; rfl, by rw [ev, infG20]; rfl,
    by rw [ev, infG24]; rfl, by rw [ev, infG25]; rfl, ?_⟩
  rw [ev, infG23, adr_eq]
  show BinOp.apply .add .W64 ((cG.envAt k g st.data).load 1 112 8)
    (BinOp.apply .mul .W64 (g 20) (BitVec.ofNat 64 4)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [l112, hF.room.g20, mul4]

/-- The slot's alias holds at `cD`. -/
theorem alias_D {m : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}
    (hG : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG m) g st) {dA : DataMem} (hF : FGd m g st.data dA)
    (hdm : st'.data.dmem = st.data.dmem) :
    ∀ q ∈ cD.aliases, q.1.eval (cD.envAt k (At2.g' σD cG cD wG.S0 (cG.envAt k g st.data)) st'.data) =
      (cD.envAt k (At2.g' σD cG cD wG.S0 (cG.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨e5, e17, e18, e20, e24, e25, e23⟩ := gG hG hF
  have hreg := cg_regs hG
  intro q hq
  simp only [cD, List.mem_singleton] at hq
  subst hq
  have hb3 : (cD.regions (At2.g' σD cG cD wG.S0 (cG.envAt k g st.data)))[3]? =
      some (At2.g' σD cG cD wG.S0 (cG.envAt k g st.data) 23, 4) := rfl
  have hb1 : (cD.regions (At2.g' σD cG cD wG.S0 (cG.envAt k g st.data)))[1]? = some (MOf m, 144) := by
    show some (_, 144) = _
    rw [e5, show g 5 = MOf m from hG.fixed.regs .rdi]
  have hR1 : (cG.regions g)[1]? = some (MOf m, 144) := by rw [hreg]; rfl
  have hMm : Mapped st.data.dmem (MOf m) 144 := fun i hi => hG.wf.mapped 1 _ _ hR1 i hi
  have hl : (cD.envAt k (At2.g' σD cG cD wG.S0 (cG.envAt k g st.data)) st'.data).load 1 112 8 =
      ptrAt st.data.dmem (RV m) := by
    refine (load_eq (off := 112) hb1 (by rw [hdm]; exact hMm) (by decide)).trans ?_
    rw [hdm]
    unfold PushKit.ptrAt RV
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  show adr.eval _ = _ + BitVec.ofInt 64 0
  rw [Env.base_eq hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e23, adr_eq]
  show BinOp.apply .add .W64 (Env.load _ 1 112 8) (BinOp.apply .mul .W64 (Env.vars _ 20) (BitVec.ofNat 64 4)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hl]
  show _ + At2.g' σD cG cD wG.S0 (cG.envAt k g st.data) 20 * _ = _
  rw [e20, hF.room.g20, mul4]

/-- **The slot**: from `cG`, at `cD` with the slot a region. -/
theorem stepG (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hG : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG m) g st) :
    Eventually stepX (fun st' => ∃ g', AtO k (m0' m) 48 (allocO (m0' m) 48 328) cD (FD m) g' st') st := by
  obtain ⟨dA, hF⟩ := hG.p
  have hreg := cg_regs hG
  obtain ⟨e5, e17, e18, e20, e24, e25, e23⟩ := gG hG hF
  refine AtO.walk hp hG wG (by walk_ret)
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨At2.g' σD cG cD wG.S0 (cG.envAt k g st.data), ?_⟩, trivial⟩
  have hdm : st'.data.dmem = st.data.dmem := by
    refine Std.ExtHashMap.ext_getElem? fun a => ?_
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact (hm.sameOutside_within hG.wf inhG.2) a fun ⟨_, h, _⟩ => (by cases h)
  have hdregs : cD.regions (At2.g' σD cG cD wG.S0 (cG.envAt k g st.data)) = rgs m g ++
      [(ptrAt st.data.dmem (RV m) + BitVec.ofNat 64 (4 * lenAt m.dmem (RV m)), 4)] := by
    show [(_, 56), (_, 144), (_, 21), (_, 4)] = _
    rw [e17, e5, e18, e23, ← hreg]
    rfl
  have hfr := slotFresh hpre hG hF (hm.kept hG.wf) hdregs
  have hpc' : st'.pc = Host.addrOf (k + cD.i) := hpc
  refine AtO.next (O' := allocO (m0' m) 48 328) (B := cD) hG hm hpc' okG (fun a ⟨_, h, _⟩ => (by cases h))
    (fun a h => .inl h) (fun r hr b n hb o ho => ?_) hG.onw hfr
    (fun r hp b n hb => hnew_of_newDirty ndG r hp b n hb (hfr r hp b n hb).2.1) (alias_D hG hF hdm)
    ⟨⟨dA, hF.congr e18 e20 e24 e25 hdm⟩, by rw [e23, hdm]⟩
  rw [hdregs, List.getElem?_append_left (by simp [rgs]; omega), ← hreg] at hb
  exact hG.outer r b n hb o ho

end

end X86.Pilot.ReadOwn
