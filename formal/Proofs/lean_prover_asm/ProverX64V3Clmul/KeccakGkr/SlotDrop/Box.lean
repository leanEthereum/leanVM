module

public import ProverX64V3Clmul.KeccakGkr.SlotDrop.Slots

/-!
# `skip_sums`' reduction slots, `Slot<(Box<SkipBlock>, Vec<[u64; 7]>)>`, and one slot's drop

`prover::Layer::skip_sums` reduces with `parallel::map_reduce_with_state`, whose slots hold a
worker's state, a `Box<SkipBlock>`, and its accumulator, a `Vec<[u64; 7]>`: 128 bytes each, the box
at byte 0, the accumulator's capacity at byte 8 (`-1`, a capacity no vector has, marks an empty
slot) and its buffer at byte 16. A full slot's drop frees the box's three vectors' buffers with a
nonzero capacity (at byte `30016` of the box), the box, and the accumulator's buffer if its capacity
is not zero (`BoxSlot.blocks`).

`slot_spec` proves one slot's drop for any `Lay` whose cursor is 16 bytes into a slot, from its
blocks' symbolic runs: the empty test (from `hS`, the capacity into `rCap`), the box into `rBox` and
its first vector's test (from `bAS`), each vector's call of `free` and the next test (from `bS`, the
box's vectors region 2), the box's call, the accumulator's test, call and the jump back (from `hS`).
`InSlot` is `Body` with `rCap` the capacity and `rBox` the box.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotDrop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr.DropSkipBlock (VecBuf ofInt_neg)

@[expose] public section

/-- A slot: its box (`nBox` bytes, the `SkipBlock`'s vectors `v1`, `v2`, `v3`) and its
accumulator's capacity and buffer (`n` bytes). -/
structure BoxSlot where
  box : BitVec 64
  cap : BitVec 64
  buf : BitVec 64
  n : Nat
  nBox : Nat
  v1 : VecBuf
  v2 : VecBuf
  v3 : VecBuf

/-- The blocks a slot's drop frees, in order: none for an empty slot. -/
def BoxSlot.blocks (s : BoxSlot) : List Blk :=
  if s.cap = noneCap then [] else
    vb s.v1 ++ vb s.v2 ++ vb s.v3 ++ [(s.box, s.nBox)] ++ opt (s.cap != 0) (s.buf, s.n)

/-- **A slot's words at `a`**: its box, capacity and buffer; if it is full, its box of at least
`30088` bytes holding the three vectors' words at byte `30016`. -/
def BoxSlot.At (d : DataMem) (a : BitVec 64) (s : BoxSlot) : Prop :=
  KeccakF.WordAt d (a + BitVec.ofNat 64 0) s.box ∧ KeccakF.WordAt d (a + BitVec.ofNat 64 8) s.cap ∧
    KeccakF.WordAt d (a + BitVec.ofNat 64 16) s.buf ∧
    (s.cap ≠ noneCap → 30088 ≤ s.nBox ∧ VecAt d (s.box + 30016#64) 0 s.v1 ∧
      VecAt d (s.box + 30016#64) 24 s.v2 ∧ VecAt d (s.box + 30016#64) 48 s.v3)

/-- The state at a full slot's box: region 2 the box's vectors, at the box the slot holds. -/
def bAS (L : Lay) : SState :=
  init [L.P + 8 + 8, L.W, 72] [(.rsp, .ptr 0 8), (L.rCur, .ptr 1 (L.c : Int)), (L.rFree, .label "free")]
    [] [] [(.load 1 0 8, 2, -30016)]

/-- The state at the box's vectors: `rBox` the box. -/
def bS (L : Lay) (rBox : Reg64) : SState :=
  init [L.P + 8 + 8, L.W, 72] [(.rsp, .ptr 0 8), (L.rCur, .ptr 1 (L.c : Int)), (L.rFree, .label "free"),
    (rBox, .ptr 2 (-30016))]

/-- The environment at slot `i`'s box. -/
abbrev bEnv (L : Lay) (m0 : MachineData) (q : BitVec 64) (i : Nat) (box : BitVec 64) (m : MachineData)
    (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm L m0, (sb L q i, L.W), (box + 30016#64, 72)] (fun _ ↦ 0) ret

/-- A full slot's box: live, of at least `30088` bytes, other than the slots' buffer. -/
structure BoxOk (σ : RtState) (buf : BitVec 64) (nOut : Nat) (s : BoxSlot) : Prop where
  live : (s.box, s.nBox) ∈ σ.live
  big : 30088 ≤ s.nBox
  ne : (s.box, s.nBox) ≠ (buf, nOut)

end

public section

theorem BoxSlot.blocks_full {s : BoxSlot} (h : s.cap ≠ noneCap) :
    s.blocks = vb s.v1 ++ vb s.v2 ++ vb s.v3 ++ [(s.box, s.nBox)] ++ opt (s.cap != 0) (s.buf, s.n) := by
  simp [BoxSlot.blocks, h]

/-- A block among `r`, `d ++ r` a prefix of distinct blocks, is not among `d`. -/
theorem notin_of_pfx {d r l : List Blk} {b : Blk} (h : d ++ r <+: l) (hn : l.Nodup) (hb : b ∈ r) :
    b ∉ d := by
  have hn' := hn.sublist h.sublist
  rw [List.nodup_append] at hn'
  exact fun h' ↦ hn'.2.2 b h' b hb rfl

/-- A byte of a full slot's box's vectors is in the box. -/
theorem box_in {box : BitVec 64} {nBox : Nat} (hn : 30088 ≤ nBox) (hbw : box.toNat + nBox ≤ 2 ^ 64)
    {j : Nat} (hj : j < 72) : InRange box nBox (box + 30016#64 + BitVec.ofNat 64 j) := by
  have h30 : (box + 30016#64).toNat = box.toNat + 30016 := toNat_add_of_lt (by omega)
  rw [Runtime.inRange_iff hbw, toNat_add_of_lt (by rw [h30]; omega), h30]
  omega

end

public section
variable [Host] {L : Lay} {rt : Runtime} {S : Nat} {σ : RtState} {cap0 buf q : BitVec 64}
  {len nOut : Nat} {bl : Nat → List Blk} {m0 mp : MachineData}

/-- At a full slot's box: `Body`, `rCap` the slot's capacity, `rBox` its box. -/
abbrev InSlot (L : Lay) (rt : Runtime) (S : Nat) (σ : RtState) (buf q : BitVec 64) (len : Nat)
    (bl : Nat → List Blk) (m0 mp : MachineData) (i : Nat) (rBox rCap : Reg64) (s : BoxSlot) (d : List Blk)
    (st : MachineState) : Prop :=
  Body L rt S σ buf q len bl m0 mp i d st ∧ st.data.regs.get64 rCap = s.cap ∧
    st.data.regs.get64 rBox = s.box

section
variable {d : List Blk} {st : MachineState} {i : Nat}

theorem InSlot.match_b {rBox rCap : Reg64} {s : BoxSlot}
    (I : InSlot L rt S σ buf q len bl m0 mp i rBox rCap s d st) (ret : BitVec 64) :
    Match (bEnv L m0 q i s.box st.data ret) (bS L rBox) st.data :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨I.1.rsp.trans frm8.symm, I.1.cur, I.1.free, I.2.2.trans (ofInt_neg _).symm, trivial⟩
    trivial trivial trivial

variable (V : Pre L rt S σ cap0 buf q len nOut bl m0) (P : Pushed L rt S σ buf m0 mp)
include V

theorem Pre.wf_b (hL : L.Ok) (hi : i < len) {s : BoxSlot} (hB : BoxOk σ buf nOut s)
    (hk : KeptOff (fun p ↦ σ.own p ∨ InBlocks d p) m0.dmem st.data.dmem) (hd : d <+: upTo bl len)
    (hBd : (s.box, s.nBox) ∉ d) (ret : BitVec 64) : (bEnv L m0 q i s.box st.data ret).WF := by
  obtain ⟨hO, h0, h1, h2, hap⟩ := V.outB hi
  have hsb := V.sb_toNat hL hi
  have := slot_le (W := L.W) hi
  have := V.T; have := V.top; have hF := V.F
  have hBap := V.stack _ hB.live
  have hbw := (V.pre.2.2.1.2.2 _ hB.live).2.1
  have hBO := apart_of_pairwise V.pre.2.2.1.2.1 hB.live hO hB.ne
  dsimp only at hBap hbw hBO
  have := hB.big
  unfold NoWrap at hbw
  have hb30 : (s.box + 30016#64).toNat = s.box.toNat + 30016 := toNat_add_of_lt (by omega)
  unfold Apart at hap hBap hBO
  rw [V.stk] at hap hBap
  refine Env.wf_of ⟨⟨V.frm_mapped hk hd, V.frm_noWrap⟩, ⟨fun j hj ↦ hk _ (fun h ↦ ?_) ?_, ?_⟩,
    ⟨fun j hj ↦ hk _ (fun h ↦ ?_) ?_, ?_⟩, trivial⟩
    (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · exact h.elim (V.live_own hO (V.slot_in hL hi hj))
      (V.live_not_blocks hd hO (fun h ↦ (V.out (by omega)).2.2.2 (hd.subset h)) (V.slot_in hL hi hj))
  · exact V.live_mapped hO (V.slot_in hL hi hj)
  · unfold NoWrap; rw [hsb]; omega
  · exact h.elim (V.live_own hB.live (box_in hB.big hbw hj))
      (V.live_not_blocks hd hB.live hBd (box_in hB.big hbw hj))
  · exact V.live_mapped hB.live (box_in hB.big hbw hj)
  · unfold NoWrap; rw [hb30]; omega
  · rcases List.mem_cons.mp he with rfl | he
    · show Apart (stackBelow m0 (L.P + 8)) (L.P + 8 + 8) (sb L q i) L.W
      unfold Apart; rw [hF, hsb]; omega
    · rw [List.mem_singleton] at he
      subst he
      show Apart (stackBelow m0 (L.P + 8)) (L.P + 8 + 8) (s.box + 30016#64) 72
      unfold Apart; rw [hF, hb30]; omega
  · rw [List.mem_singleton] at he
    subst he
    show Apart (sb L q i) L.W (s.box + 30016#64) 72
    unfold Apart; rw [hsb, hb30]; omega

include P in
/-- A word of a full slot's box's vectors, the box not yet freed. -/
theorem Body.load_box (B : Body L rt S σ buf q len bl m0 mp i d st) {s : BoxSlot}
    (hB : BoxOk σ buf nOut s) (hBd : (s.box, s.nBox) ∉ d) {o : Nat} (ho : o + 8 ≤ 72) {w : BitVec 64}
    (hw : KeccakF.WordAt m0.dmem (s.box + 30016#64 + BitVec.ofNat 64 o) w)
    {env : Env} (henv : env.mem0 = st.data.dmem) (hb : env.base 2 = s.box + 30016#64) :
    env.load 2 o 8 = w := by
  have hbw := (V.pre.2.2.1.2.2 _ hB.live).2.1
  refine KeccakF.load_of_wordAt ?_
  rw [henv, hb]
  refine BytesAt.of_same hw fun j hj ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  rw [add_add_ofNat]
  exact B.get_live V P B.pfx hB.live hBd (box_in hB.big hbw (by omega))

include P in
/-- **A call of `free` on a box's vector's buffer**, from `bS`: `InSlot` after it, the buffer freed. -/
theorem box_call (hL : L.Ok) (hdk : DfKept) (hfree : FreeSpec rt S) {rBox rCap : Reg64}
    (hcs : calleeSaved rBox = true ∧ calleeSaved rCap = true) {s : BoxSlot} (hB : BoxOk σ buf nOut s)
    {bc : List Directive} {kc : Nat} {S' : SState} {o : Nat} {v : VecBuf} {r : List Blk}
    {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc (bS L rBox) = some (S', .call "free"))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hkeep : keeps (bS L rBox) S' = true) (hrdi : S'.reg .rdi = some (.load 2 (o + 8) 8)) (ho : o + 16 ≤ 72)
    (hv : VecAt m0.dmem (s.box + 30016#64) o v) (hvc : v.cap ≠ 0)
    (I : InSlot L rt S σ buf q len bl m0 mp i rBox rCap s d st) (hpc : st.pc = Host.addrOf kc)
    (hBd : (s.box, s.nBox) ∉ d) (hpf : d ++ (v.buf, v.n) :: r <+: upTo bl len)
    (cont : ∀ st', st'.pc = Host.addrOf (kc + bc.length) →
      InSlot L rt S σ buf q len bl m0 mp i rBox rCap s (d ++ vb v) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hl, hp'⟩ := V.pfx_call hpf
  have hdv : (Sym.load 2 (o + 8) 8).eval
      (bEnv L m0 q i s.box st.data (Host.addrOf (kc + bc.length)).toBitVec) = v.buf :=
    I.1.load_box V P hB hBd (o := o + 8) (by omega) hv.2
      (env := bEnv L m0 q i s.box st.data (Host.addrOf (kc + bc.length)).toBitVec) rfl rfl
  refine I.1.call V P hL hdk hfree (b := (v.buf, v.n)) hk hx (V.wf_b hL I.1.il hB (I.1.toTail.kept P) I.1.pfx hBd _) rfl
    (I.match_b _) rfl rfl hmem hrsp hkeep hrdi hdv hpc hl hp'
    fun st3 B3 hpc3 hsv3 ↦ cont st3 hpc3 ⟨by rw [vb_ne hvc]; exact B3,
      (hsv3 rCap hcs.2).trans I.2.1, (hsv3 rBox hcs.1).trans I.2.2⟩

include P in
/-- **A box's vector**, from its test (from `bS`): its buffer freed if its capacity is not zero. -/
theorem box_phase (hL : L.Ok) (hdk : DfKept) (hfree : FreeSpec rt S) {rBox rCap : Reg64}
    (hcs : calleeSaved rBox = true ∧ calleeSaved rCap = true) {s : BoxSlot} (hB : BoxOk σ buf nOut s)
    {bt bc : List Directive} {kt kc : Nat} {St S' : SState} {o : Nat} {l : Label} {v : VecBuf}
    {r : List Blk}
    (hkt : bt.IsInfixAt Host.prog kt)
    (hxt : exec bt (bS L rBox) = some (St, .cond (.cmp .eq .W64 (.load 2 o 8) (.lit 0)) l)) (hmt : St.mem = [])
    (hlt : ∀ r ∈ loopRegs L, St.reg r = (bS L rBox).reg r ∧ ((bS L rBox).reg r).isSome = true)
    (hrt : St.reg rBox = (bS L rBox).reg rBox ∧ St.reg rCap = (bS L rBox).reg rCap ∧
      ((bS L rBox).reg rBox).isSome = true ∧ ((bS L rBox).reg rCap).isSome = true)
    (hl : Kraken.label! l = Host.addrOf (kc + bc.length)) (hkc : kt + bt.length = kc)
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc (bS L rBox) = some (S', .call "free"))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hkeep : keeps (bS L rBox) S' = true) (hrdi : S'.reg .rdi = some (.load 2 (o + 8) 8)) (ho : o + 16 ≤ 72)
    (hv : VecAt m0.dmem (s.box + 30016#64) o v)
    (I : InSlot L rt S σ buf q len bl m0 mp i rBox rCap s d st) (hpc : st.pc = Host.addrOf kt)
    (hBd : (s.box, s.nBox) ∉ d) (hpf : v.cap ≠ 0 → d ++ (v.buf, v.n) :: r <+: upTo bl len) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kc + bc.length) ∧
      InSlot L rt S σ buf q len bl m0 mp i rBox rCap s (d ++ vb v) st') st := by
  have hm := I.match_b 0
  refine I.1.test hdk hkt hxt (V.wf_b hL I.1.il hB (I.1.toTail.kept P) I.1.pfx hBd 0) hm rfl hmt hlt hpc
    fun st1 B1 hm1 hpc1 ↦ ?_
  have I1 : InSlot L rt S σ buf q len bl m0 mp i rBox rCap s d st1 :=
    ⟨B1, (reg_kept hm hm1 hrt.2.1 hrt.2.2.2).trans I.2.1, (reg_kept hm hm1 hrt.1 hrt.2.2.1).trans I.2.2⟩
  rw [cap_test (I.1.load_box V P hB hBd (o := o) (by omega) hv.1
    (env := bEnv L m0 q i s.box st.data 0) rfl rfl)] at hpc1
  by_cases hc : v.cap = 0
  · rw [show (v.cap != 0) = false by simp [hc]] at hpc1
    simp only [Bool.not_false, ↓reduceIte] at hpc1
    refine .done _ ⟨hpc1.trans hl, ?_⟩
    rw [vb_zero hc, List.append_nil]
    exact I1
  · rw [show (v.cap != 0) = true from bne_iff_ne.mpr hc] at hpc1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [hkc] at hpc1
    exact box_call V P hL hdk hfree hcs hB hk hx hmem hrsp hkeep hrdi ho hv hc I1 hpc1 hBd (hpf hc)
      fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩

include P in
/-- **A slot's drop**, from its empty test (`bH`) to the move to the next (`kN`): nothing for an
empty slot; else the box's vectors' buffers (`bA`, `b1`, `bT2`, `b2`, `bT3`, `b3`), the box (`bB`)
and the accumulator's buffer (`bT`, `bC`, `bJ`). -/
theorem slot_spec (hL : L.Ok) (hW : 24 ≤ L.W) (hdk : DfKept) (hfree : FreeSpec rt S) {xs : Nat → BoxSlot}
    (hbl : bl = fun i ↦ (xs i).blocks) {rBox rCap : Reg64}
    (hcs : calleeSaved rBox = true ∧ calleeSaved rCap = true)
    {bH bA b1 bT2 b2 bT3 b3 bB bT bC bJ : List Directive}
    {kH kA k1 kT2 k2 kT3 k3 kB kT kC kJ kN : Nat}
    {SH SA S1 ST2 S2 ST3 S3 SB ST SC SJ : SState} {lN lA lT2 lT3 : Label}
    -- The empty test.
    (hkH : bH.IsInfixAt Host.prog kH)
    (hxH : exec bH (hS L) = some (SH, .cond (.cmp .eq .W64 (.load 1 8 8) (.lit 18446744073709551615)) lN))
    (hmH : SH.mem = []) (hlH : ∀ r ∈ loopRegs L, SH.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true)
    (hcH : SH.reg rCap = some (.load 1 8 8)) (hlN : Kraken.label! lN = Host.addrOf kN)
    (hnH : kH + bH.length = kA)
    -- The box, and its first vector's test.
    (hkA : bA.IsInfixAt Host.prog kA)
    (hxA : exec bA (bAS L) = some (SA, .cond (.cmp .eq .W64 (.load 2 0 8) (.lit 0)) lA)) (hmA : SA.mem = [])
    (hlA : ∀ r ∈ loopRegs L, SA.reg r = (bAS L).reg r ∧ ((bAS L).reg r).isSome = true)
    (hcA : SA.reg rCap = (bAS L).reg rCap ∧ ((bAS L).reg rCap).isSome = true)
    (hbA : SA.reg rBox = some (.load 1 0 8)) (hlA' : Kraken.label! lA = Host.addrOf kT2)
    (hnA : kA + bA.length = k1)
    -- The first vector's call.
    (hk1 : b1.IsInfixAt Host.prog k1) (hx1 : exec b1 (bS L rBox) = some (S1, .call "free"))
    (hm1 : S1.mem = [⟨0, 0, 8, .retAddr⟩])
    (hr1 : S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some (.load 2 8 8))
    (hkp1 : keeps (bS L rBox) S1 = true) (hn1 : k1 + b1.length = kT2)
    -- The second vector.
    (hkT2 : bT2.IsInfixAt Host.prog kT2)
    (hxT2 : exec bT2 (bS L rBox) = some (ST2, .cond (.cmp .eq .W64 (.load 2 24 8) (.lit 0)) lT2))
    (hmT2 : ST2.mem = [])
    (hlT2 : ∀ r ∈ loopRegs L, ST2.reg r = (bS L rBox).reg r ∧ ((bS L rBox).reg r).isSome = true)
    (hrT2 : ST2.reg rBox = (bS L rBox).reg rBox ∧ ST2.reg rCap = (bS L rBox).reg rCap ∧
      ((bS L rBox).reg rBox).isSome = true ∧ ((bS L rBox).reg rCap).isSome = true)
    (hlT2' : Kraken.label! lT2 = Host.addrOf kT3) (hnT2 : kT2 + bT2.length = k2)
    (hk2 : b2.IsInfixAt Host.prog k2) (hx2 : exec b2 (bS L rBox) = some (S2, .call "free"))
    (hm2 : S2.mem = [⟨0, 0, 8, .retAddr⟩])
    (hr2 : S2.reg .rsp = some (.ptr 0 0) ∧ S2.reg .rdi = some (.load 2 32 8))
    (hkp2 : keeps (bS L rBox) S2 = true) (hn2 : k2 + b2.length = kT3)
    -- The third vector.
    (hkT3 : bT3.IsInfixAt Host.prog kT3)
    (hxT3 : exec bT3 (bS L rBox) = some (ST3, .cond (.cmp .eq .W64 (.load 2 48 8) (.lit 0)) lT3))
    (hmT3 : ST3.mem = [])
    (hlT3 : ∀ r ∈ loopRegs L, ST3.reg r = (bS L rBox).reg r ∧ ((bS L rBox).reg r).isSome = true)
    (hrT3 : ST3.reg rBox = (bS L rBox).reg rBox ∧ ST3.reg rCap = (bS L rBox).reg rCap ∧
      ((bS L rBox).reg rBox).isSome = true ∧ ((bS L rBox).reg rCap).isSome = true)
    (hlT3' : Kraken.label! lT3 = Host.addrOf kB) (hnT3 : kT3 + bT3.length = k3)
    (hk3 : b3.IsInfixAt Host.prog k3) (hx3 : exec b3 (bS L rBox) = some (S3, .call "free"))
    (hm3 : S3.mem = [⟨0, 0, 8, .retAddr⟩])
    (hr3 : S3.reg .rsp = some (.ptr 0 0) ∧ S3.reg .rdi = some (.load 2 56 8))
    (hkp3 : keeps (bS L rBox) S3 = true) (hn3 : k3 + b3.length = kB)
    -- The box's call.
    (hkB : bB.IsInfixAt Host.prog kB) (hxB : exec bB (bS L rBox) = some (SB, .call "free"))
    (hmB : SB.mem = [⟨0, 0, 8, .retAddr⟩])
    (hrB : SB.reg .rsp = some (.ptr 0 0) ∧ SB.reg .rdi = some (.ptr 2 (-30016)))
    (hkpB : keeps (bS L rBox) SB = true) (hnB : kB + bB.length = kT)
    -- The accumulator.
    (hkT : bT.IsInfixAt Host.prog kT)
    (hxT : exec bT (hS L) = some (ST, .cond (.cmp .eq .W64 (.bin .and .W64 (.reg rCap) (.reg rCap)) (.lit 0)) lN))
    (hmT : ST.mem = []) (hlT : ∀ r ∈ loopRegs L, ST.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true)
    (hnT : kT + bT.length = kC)
    (hkC : bC.IsInfixAt Host.prog kC) (hxC : exec bC (hS L) = some (SC, .call "free"))
    (hmC : SC.mem = [⟨0, 0, 8, .retAddr⟩])
    (hrC : SC.reg .rsp = some (.ptr 0 0) ∧ SC.reg .rdi = some (.load 1 16 8))
    (hkpC : keeps (hS L) SC = true) (hnC : kC + bC.length = kJ)
    (hkJ : bJ.IsInfixAt Host.prog kJ) (hxJ : exec bJ (hS L) = some (SJ, .jump lN)) (hmJ : SJ.mem = [])
    (hlJ : ∀ r ∈ loopRegs L, SJ.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true)
    -- The slot.
    (hxs : (xs i).At m0.dmem (sb L q i))
    (B : Body L rt S σ buf q len bl m0 mp i (upTo bl i) st) (hpc : st.pc = Host.addrOf kH) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf kN ∧
      Body L rt S σ buf q len bl m0 mp i (upTo bl (i + 1)) st') st := by
  have hil := B.il
  obtain ⟨hw0, hw8, hw16, hsome⟩ := hxs
  have hnd := V.nodup
  have hL1 : upTo bl (i + 1) <+: upTo bl len := upTo_prefix _ (by omega)
  have hbi : bl i = (xs i).blocks := by rw [hbl]
  have hwf := V.wf_h hL hil (B.toTail.kept P) B.pfx 0
  have hcapl : (hEnv L m0 q i st.data 0).load 1 8 8 = (xs i).cap :=
    B.load_slot V P hL (o := 8) (by omega) hw8 rfl rfl
  -- The empty test: an empty slot, on to the next.
  refine B.test hdk hkH hxH hwf (B.match_h 0) rfl hmH hlH hpc fun st1 B1 hmm1 hpc1 ↦ ?_
  have hnone : (SBool.cmp .eq .W64 (.load 1 8 8) (.lit 18446744073709551615)).eval
      (hEnv L m0 q i st.data 0) = ((xs i).cap == noneCap) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcapl]
  rw [hnone] at hpc1
  by_cases hc : (xs i).cap = noneCap
  · simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hlN] at hpc1
    refine .done _ ⟨hpc1, ?_⟩
    rw [upTo_succ, hbi, show (xs i).blocks = [] by simp [BoxSlot.blocks, hc], List.append_nil]
    exact B1
  simp only [beq_iff_eq, hc, ↓reduceIte] at hpc1
  rw [hnH] at hpc1
  obtain ⟨hbig, hv1, hv2, hv3⟩ := hsome hc
  have hrcap1 : st1.data.regs.get64 rCap = (xs i).cap := by rw [hmm1.regs _ _ hcH]; exact hcapl
  have hU : upTo bl (i + 1) = upTo bl i ++ (vb (xs i).v1 ++ (vb (xs i).v2 ++ (vb (xs i).v3 ++
      (((xs i).box, (xs i).nBox) :: opt ((xs i).cap != 0) ((xs i).buf, (xs i).n))))) := by
    rw [upTo_succ, hbi, BoxSlot.blocks_full hc]
    simp
  have hLL := hU ▸ hL1
  have hBin : ((xs i).box, (xs i).nBox) ∈ upTo bl len := hL1.subset (by rw [hU]; simp)
  have hB : BoxOk σ buf nOut (xs i) :=
    ⟨V.live _ hBin, hbig, fun e ↦ (V.out (by omega)).2.2.2 (e ▸ hBin)⟩
  have hBU : ((xs i).box, (xs i).nBox) ∉ upTo bl i :=
    notin_of_pfx (r := vb (xs i).v1 ++ (vb (xs i).v2 ++ (vb (xs i).v3 ++
      (((xs i).box, (xs i).nBox) :: opt ((xs i).cap != 0) ((xs i).buf, (xs i).n))))) hLL hnd (by simp)
  -- The box from the slot, its first vector's test.
  have hbox : (bEnv L m0 q i (xs i).box st1.data 0).load 1 0 8 = (xs i).box :=
    B1.load_slot V P hL (o := 0) (by omega) hw0 rfl rfl
  have hmAS : Match (bEnv L m0 q i (xs i).box st1.data 0) (bAS L) st1.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨B1.rsp.trans frm8.symm, B1.cur, B1.free, trivial⟩ trivial
      trivial ⟨by show _ = (xs i).box + 30016#64 + _; rw [show (Sym.load 1 0 8).eval _ = _ from hbox]
                  exact (ofInt_neg _).symm, trivial⟩
  refine B1.test hdk hkA hxA (V.wf_b hL hil hB (B1.toTail.kept P) B1.pfx hBU 0) hmAS rfl hmA hlA hpc1
    fun st2 B2 hmm2 hpc2 ↦ ?_
  have I2 : InSlot L rt S σ buf q len bl m0 mp i rBox rCap (xs i) (upTo bl i) st2 :=
    ⟨B2, (reg_kept hmAS hmm2 hcA.1 hcA.2).trans hrcap1, by rw [hmm2.regs _ _ hbA]; exact hbox⟩
  rw [cap_test (B1.load_box V P hB hBU (o := 0) (by omega) hv1.1
    (env := bEnv L m0 q i (xs i).box st1.data 0) rfl rfl)] at hpc2
  have ph1 : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf kT2 ∧
      InSlot L rt S σ buf q len bl m0 mp i rBox rCap (xs i) (upTo bl i ++ vb (xs i).v1) st') st2 := by
    by_cases hc1 : (xs i).v1.cap = 0
    · rw [show ((xs i).v1.cap != 0) = false by simp [hc1]] at hpc2
      simp only [Bool.not_false, ↓reduceIte] at hpc2
      refine .done _ ⟨hpc2.trans hlA', ?_⟩
      rw [vb_zero hc1, List.append_nil]
      exact I2
    · rw [show ((xs i).v1.cap != 0) = true from bne_iff_ne.mpr hc1] at hpc2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
      rw [hnA] at hpc2
      exact box_call V P hL hdk hfree hcs hB hk1 hx1 hm1 hr1.1 hkp1 hr1.2 (by omega) hv1 hc1 I2 hpc2 hBU
        (r := vb (xs i).v2 ++ (vb (xs i).v3 ++
          (((xs i).box, (xs i).nBox) :: opt ((xs i).cap != 0) ((xs i).buf, (xs i).n))))
        (by rw [vb_ne hc1] at hLL; simpa using hLL) fun st' h1 h2 ↦ .done _ ⟨by rw [h1, hn1], h2⟩
  refine Eventually.bind ph1 fun st3 ⟨hpc3, I3⟩ ↦ ?_
  -- The second and third vectors.
  have hBd1 : ((xs i).box, (xs i).nBox) ∉ upTo bl i ++ vb (xs i).v1 :=
    notin_of_pfx (r := vb (xs i).v2 ++ (vb (xs i).v3 ++
      (((xs i).box, (xs i).nBox) :: opt ((xs i).cap != 0) ((xs i).buf, (xs i).n)))) (by simpa using hLL)
      hnd (by simp)
  refine Eventually.bind (box_phase V P hL hdk hfree hcs hB hkT2 hxT2 hmT2 hlT2 hrT2 (by rw [hlT2', hn2])
    hnT2 hk2 hx2 hm2 hr2.1 hkp2 hr2.2 (by omega) hv2 I3 hpc3 hBd1
    (r := vb (xs i).v3 ++ (((xs i).box, (xs i).nBox) :: opt ((xs i).cap != 0) ((xs i).buf, (xs i).n)))
    fun hc2 ↦ by rw [vb_ne hc2] at hLL; simpa using hLL) fun st4 ⟨hpc4, I4⟩ ↦ ?_
  rw [hn2] at hpc4
  have hBd2 : ((xs i).box, (xs i).nBox) ∉ upTo bl i ++ vb (xs i).v1 ++ vb (xs i).v2 :=
    notin_of_pfx (r := vb (xs i).v3 ++
      (((xs i).box, (xs i).nBox) :: opt ((xs i).cap != 0) ((xs i).buf, (xs i).n))) (by simpa using hLL)
      hnd (by simp)
  refine Eventually.bind (box_phase V P hL hdk hfree hcs hB hkT3 hxT3 hmT3 hlT3 hrT3 (by rw [hlT3', hn3])
    hnT3 hk3 hx3 hm3 hr3.1 hkp3 hr3.2 (by omega) hv3 I4 hpc4 hBd2
    (r := ((xs i).box, (xs i).nBox) :: opt ((xs i).cap != 0) ((xs i).buf, (xs i).n))
    fun hc3 ↦ by rw [vb_ne hc3] at hLL; simpa using hLL) fun st5 ⟨hpc5, I5⟩ ↦ ?_
  rw [hn3] at hpc5
  -- The box.
  have hBd5 : ((xs i).box, (xs i).nBox) ∉ upTo bl i ++ vb (xs i).v1 ++ vb (xs i).v2 ++ vb (xs i).v3 :=
    notin_of_pfx (r := ((xs i).box, (xs i).nBox) :: opt ((xs i).cap != 0) ((xs i).buf, (xs i).n))
      (by simpa using hLL) hnd (by simp)
  obtain ⟨hl5, hp5⟩ := V.pfx_call (d := upTo bl i ++ vb (xs i).v1 ++ vb (xs i).v2 ++ vb (xs i).v3)
    (r := opt ((xs i).cap != 0) ((xs i).buf, (xs i).n)) (by simpa using hLL)
  refine I5.1.call V P hL hdk hfree (b := ((xs i).box, (xs i).nBox)) hkB hxB
    (V.wf_b hL hil hB (I5.1.toTail.kept P) I5.1.pfx hBd5 _) rfl (I5.match_b _) rfl rfl hmB hrB.1 hkpB hrB.2
    (by show (xs i).box + 30016#64 + BitVec.ofInt 64 (-30016) = _; exact ofInt_neg _) hpc5 hl5 hp5
    fun st6 B6 hpc6 hsv6 ↦ ?_
  rw [hnB] at hpc6
  -- The accumulator.
  have hrcap6 : st6.data.regs.get64 rCap = (xs i).cap := (hsv6 rCap hcs.2).trans I5.2.1
  refine B6.test hdk hkT hxT (V.wf_h hL hil (B6.toTail.kept P) B6.pfx 0) (B6.match_h 0) rfl hmT hlT hpc6
    fun st7 B7 _ hpc7 ↦ ?_
  have hcb : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg rCap) (.reg rCap)) (.lit 0)).eval
      (hEnv L m0 q i st6.data 0) = ((xs i).cap == 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, Env.ofMachine_regs, hrcap6,
      BitVec.and_self]
    rfl
  rw [hcb] at hpc7
  have hfin : upTo bl i ++ vb (xs i).v1 ++ vb (xs i).v2 ++ vb (xs i).v3 ++ [((xs i).box, (xs i).nBox)] ++
      opt ((xs i).cap != 0) ((xs i).buf, (xs i).n) = upTo bl (i + 1) := by
    rw [hU]; simp
  by_cases hcz : (xs i).cap = 0
  · simp only [hcz, beq_self_eq_true, ↓reduceIte] at hpc7
    rw [hlN] at hpc7
    refine .done _ ⟨hpc7, ?_⟩
    rw [← hfin, show opt ((xs i).cap != 0) ((xs i).buf, (xs i).n) = [] by simp [opt, hcz], List.append_nil]
    exact B7
  · simp only [beq_iff_eq, hcz, ↓reduceIte] at hpc7
    rw [hnT] at hpc7
    have ho : opt ((xs i).cap != 0) ((xs i).buf, (xs i).n) = [((xs i).buf, (xs i).n)] := by
      rw [show ((xs i).cap != 0) = true from bne_iff_ne.mpr hcz]
      rfl
    obtain ⟨hl7, hp7⟩ := V.pfx_call
      (d := upTo bl i ++ vb (xs i).v1 ++ vb (xs i).v2 ++ vb (xs i).v3 ++ [((xs i).box, (xs i).nBox)])
      (r := []) (by rw [ho] at hLL; simpa using hLL)
    refine B7.call V P hL hdk hfree (b := ((xs i).buf, (xs i).n)) hkC hxC
      (V.wf_h hL hil (B7.toTail.kept P) B7.pfx _) rfl (B7.match_h _) rfl rfl hmC hrC.1 hkpC hrC.2
      (B7.load_slot V P hL (o := 16) (by omega) hw16
        (env := hEnv L m0 q i st7.data (Host.addrOf (kC + bC.length)).toBitVec) rfl rfl)
      hpc7 hl7 hp7 fun st8 B8 hpc8 _ ↦ ?_
    rw [hnC] at hpc8
    refine B8.jump hdk hkJ hxJ (V.wf_h hL hil (B8.toTail.kept P) B8.pfx 0) (B8.match_h 0) rfl hmJ hlJ hpc8
      fun st9 B9 hpc9 ↦ .done _ ⟨by rw [hpc9, hlN], ?_⟩
    rw [← hfin, ho]
    exact B9

end

end

end ProverX64V3Clmul.KeccakGkr.SlotDrop
