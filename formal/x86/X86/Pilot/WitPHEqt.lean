module

public import X86.Pilot.WitPHEqtPre

/-!
# `Witness::prove`'s head: `eq_table(r)` at a call site

`eqtOwn`: back from the call, the result slot holds `eq_table(r)` (`eqL`), a vector whose block the call allocated.
`eqtCall`: the call by `eq_table`'s contract, the continuation given its frame (`CX` with the slot and `Z D n` bytes
of stack), the registry and the vector.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt eAt vecE)
open X86.Pilot.EqTableSerial (El toV TblAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2)

@[expose] public section

theorem elOf_pair (hi lo : BitVec 64) : elOf (pair hi lo) = (lo, hi) := by
  unfold elOf pair
  rw [BitVec.extractLsb'_append64_lo, BitVec.extractLsb'_append64_hi]

theorem elOf_eAt (d : DataMem) (p : BitVec 64) (k : Nat) :
    elOf (eAt d p k) = (word d (p + BitVec.ofNat 64 (16 * k)),
      word d (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8)) := by
  unfold eAt
  rw [elOf_pair, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `eq_table` of the elements at `p`, read as `EqTab.eqTab` reads them. -/
theorem eqL_esAt (d : DataMem) (p : BitVec 64) (n : Nat) (j : Nat) :
    EqTab.eqTab (fun k => elOf ((esAt d p n).getD k 0)) (esAt d p n).length j =
      EqTab.eqTab (fun k => (word d (p + BitVec.ofNat 64 (16 * k)),
        word d (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8))) n j := by
  have hl : (esAt d p n).length = n := by simp [esAt]
  rw [hl]
  refine EqTab.eqTab_congr n (fun i hi => ?_) j
  have : (esAt d p n).getD i 0 = eAt d p i := by simp [esAt, hi]
  rw [this, elOf_eAt]

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A byte of a fresh block was not data memory. -/
theorem fresh_none {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Fresh d d' p n) {q : BitVec 64}
    (hq : InRange p n q) : d.get? q = none := by
  have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := h.2.1 _ hq
  rwa [e] at this

/-- **Back from `eq_table`**: the slot holds `eq_table(r)`, its block the call's. -/
theorem eqtOwn {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {D o n : Nat}
    (ho1 : 32 ≤ o) (ho2 : o + 24 ≤ 87936) (hdi : EqTableSerial.outOf st1.data = G m + BitVec.ofNat 64 o)
    (hdx : EqTableSerial.nOf st1.data = n) (hn : n < 10) (hq : EqTab.Post D st1.data st2.data) :
    OwnV m st2.data.dmem (G m + BitVec.ofNat 64 o)
      (eqL (esAt st1.data.dmem (EqTableSerial.rP st1.data) n)) := by
  obtain ⟨hc, hl, hne, -, hfr, hlv, -, htb, -, -⟩ := hq
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hlen : EqTableSerial.lenOf st1.data = 2 ^ n := by unfold EqTableSerial.lenOf; rw [hdx]
  have h2n : 2 ^ n < 1024 := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hn
    simpa using this
  have hsz : EqTableSerial.szOf st1.data = 2 ^ n * 16 := by unfold EqTableSerial.szOf; rw [hlen]; omega
  rw [hdi] at hc hl
  have hcap : capAt st2.data.dmem (G m + BitVec.ofNat 64 o) = 2 ^ n := by
    unfold capAt; rw [hc, hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hln : lenAt st2.data.dmem (G m + BitVec.ofNat 64 o) = 2 ^ n := by
    unfold lenAt; rw [hl, hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hp : ptrAt st2.data.dmem (G m + BitVec.ofNat 64 o) = EqTableSerial.blk st1.data st2.data := by
    unfold ptrAt EqTableSerial.blk; rw [hdi]
  rw [hsz] at hfr hlv
  obtain ⟨oM, -, -⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 o) (n := 24)
    (by rw [eo]; omega) (by rw [eo]; omega)
  refine ⟨⟨by rw [hln, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩, ?_, fun _ i hi => ?_⟩
  · rw [hp, hcap]
    refine ⟨hne, hlv, hfr.2.2.1, hfr.1, hfr.2.2.2, apart_of_out hfr.1 (by omega) (by decide) fun i hi hx => ?_⟩
    have h1 := fresh_none hfr hx
    have h2 := (oM.of_kept h.k1) i hi
    rw [h1] at h2
    exact absurd h2 (by decide)
  · have hl' : (esAt st1.data.dmem (EqTableSerial.rP st1.data) n).length = n := by simp [esAt]
    rw [hdx] at htb
    unfold vecE eqL
    rw [hp, hln]
    simp only [eqL_esAt]
    rw [hl']
    unfold esAt
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < 2 ^ n := List.mem_range.mp hj
    obtain ⟨w0, w1⟩ := htb j (by rw [hlen]; exact hj')
    unfold eAt toV
    rw [show EqTableSerial.blk st1.data st2.data + BitVec.ofNat 64 (16 * j + 8) =
      EqTableSerial.blk st1.data st2.data + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add], w0, w1]
    rfl
  · rw [hcap] at hi
    rw [hp]
    have := fresh_none hfr (inRange_add hfr.1 hi)
    exact bd_gone bd (none_of_kept h.k1 this)

omit [XHostV] in
/-- **Back from `eq_table`**: the slot's block was not data memory at the call. -/
theorem eqtFresh {st1 st2 : MachineState} {D o n : Nat} {G0 : BitVec 64}
    (hdi : EqTableSerial.outOf st1.data = G0 + BitVec.ofNat 64 o)
    (hdx : EqTableSerial.nOf st1.data = n) (hn : n < 10) (hq : EqTab.Post D st1.data st2.data) :
    ∀ i < capAt st2.data.dmem (G0 + BitVec.ofNat 64 o) * 16,
      st1.data.dmem.get? (ptrAt st2.data.dmem (G0 + BitVec.ofNat 64 o) + BitVec.ofNat 64 i) = none := by
  obtain ⟨hc, -, -, -, hfr, -⟩ := hq
  have hlen : EqTableSerial.lenOf st1.data = 2 ^ n := by unfold EqTableSerial.lenOf; rw [hdx]
  have h2n : 2 ^ n < 1024 := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hn
    simpa using this
  have hsz : EqTableSerial.szOf st1.data = 2 ^ n * 16 := by unfold EqTableSerial.szOf; rw [hlen]; omega
  rw [hdi] at hc
  have hcap : capAt st2.data.dmem (G0 + BitVec.ofNat 64 o) = 2 ^ n := by
    unfold capAt; rw [hc, hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hp : ptrAt st2.data.dmem (G0 + BitVec.ofNat 64 o) = EqTableSerial.blk st1.data st2.data := by
    unfold ptrAt EqTableSerial.blk; rw [hdi]
  rw [hsz] at hfr
  intro i hi
  rw [hcap] at hi
  rw [hp]
  exact fresh_none hfr (inRange_add hfr.1 hi)

/-- `eq_table`'s label. -/
def eqtL : Label := X86.Code.F.Multilinear_eq_table_522dbc3e.sym

/-- **`eq_table(r)` from a call site**, by its contract for fewer than 10 coordinates (`eq_table` then runs
`eq_table_serial` and reaches no `dispatch`, so the contract needs no single-thread ambient state): the continuation
gets the frame (the slot and `Z D n` bytes of stack), the registry at data bytes, the caller's words and registers,
and the vector at the slot. -/
theorem eqtCall {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {D : Nat} (hD : D + 200 ≤ K)
    (heq : Spec (Labels.label eqtL) (fun m => EqTab.Pre D m ∧ EqTableSerial.nOf m < 10) (EqTab.Post D))
    {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o n i : Nat}
    (ho1 : 32 ≤ o) (ho2 : o + 24 ≤ 87936) (hdi : EqTableSerial.outOf st1.data = G m + BitVec.ofNat 64 o)
    (hdx : EqTableSerial.nOf st1.data = n) (hn0 : 0 < n) (hn : n < 10)
    (hrM : Mapped st1.data.dmem (EqTableSerial.rP st1.data) (16 * n))
    (hrN : NoWrap (EqTableSerial.rP st1.data) (16 * n))
    (hrG : Apart (EqTableSerial.rP st1.data) (16 * n) base size)
    (hrS : Apart (EqTableSerial.rP st1.data) (16 * n) (Stack K m).1 (Stack K m).2)
    (hz : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32) {env : Env}
    (hpc1 : Stop.Ok env k st1 (.call eqtL i)) {Q : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i) → rspOf st2.data = rspOf st1.data + 8#64 →
      SameOutside st1.data.dmem st2.data.dmem (CX m o 24 (stack + D + 176) st1.data) →
      Kept st1.data.dmem st2.data.dmem →
      (∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q) →
      CallFrame st.data (PB m) (svWs m) st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      OwnV m st2.data.dmem (G m + BitVec.ofNat 64 o) (eqL (esAt st1.data.dmem (EqTableSerial.rP st1.data) n)) →
      (∀ i < capAt st2.data.dmem (G m + BitVec.ofNat 64 o) * 16,
        st1.data.dmem.get? (ptrAt st2.data.dmem (G m + BitVec.ofNat 64 o) + BitVec.ofNat 64 i) = none) →
      Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  have hZ : EqTab.Z D (EqTableSerial.nOf st1.data) = stack + D + 176 := by
    unfold EqTab.Z; rw [hdx, Nat.div_eq_of_lt hn]; omega
  have hKD : EqTab.K D st1.data = G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 (stack + D + 176) := by
    unfold EqTab.K; rw [hZ, h.sp]
  refine CallFrame.step (hcCf hK hpre bd h) hpc1 heq
    ⟨eqtPre hK hD hpre bd h ho1 ho2 hdi hdx hn0 hn hrM hrN hrG hrS hz, by rw [hdx]; exact hn⟩
    (X := CX m o 24 (stack + D + 176) st1.data) (fun d' hq => ⟨hq.2.2.2.2.2.2.2.2.1.mono fun q hx => ?_,
      hq.2.2.2.2.2.2.2.2.2⟩) (hcWs hK hpre bd h ⟨ho1, ho2, by omega⟩)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => cont st2 hpc2 hsp2 ?_ hq.2.2.2.2.2.2.2.2.2.2.1 ?_ hcf2 hcs2
      (eqtOwn hK hpre bd h ho1 ho2 hdi hdx hn hq) (eqtFresh hdi hdx hn hq)
  · rcases hx with h' | h' | h' | h'
    · rw [hdi] at h'; exact .inl h'
    · rw [hKD, hZ] at h'; exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inl h')
  · refine hq.2.2.2.2.2.2.2.2.1.mono fun q hx => ?_
    rcases hx with h' | h' | h' | h'
    · rw [hdi] at h'; exact .inl h'
    · rw [hKD, hZ] at h'; exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inl h')
  · intro q hq1
    refine hq.2.2.2.2.2.2.1 q (fun he => ?_) hq1
    subst he
    have := fresh_none hq.2.2.2.2.1 (q := EqTableSerial.blk st1.data st2.data)
      (inRange_add (i := 0) (n := EqTableSerial.szOf st1.data) hq.2.2.2.2.1.1 (by
        unfold EqTableSerial.szOf EqTableSerial.lenOf
        have := Nat.two_pow_pos (EqTableSerial.nOf st1.data); omega) |> fun e => by rwa [BitVec.add_zero] at e)
    rw [this] at hq1
    exact absurd hq1 (by decide)

end

end

end X86.Pilot.WitPHead
