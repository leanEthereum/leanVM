module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Head
public meta import ProverX64V3Clmul.KeccakGkr.PolyEval.Head
public import ProverX64V3Clmul.KeccakGkr.PolyEval.ChunkRun
public meta import ProverX64V3Clmul.KeccakGkr.PolyEval.ChunkRun

/-!
# `PolyEval::new`'s chunks

**`loop`**: from chunk `c` at `b12` (`AtC`), the machine reaches the end `b19` (`Ed`) with all
`n` tables written. One chunk (`iter`): `b12` saves the chunk's slots and zeroes the frame's table
by `memset` (`MemsetSpec`); `chunk_spec` fills it with `byte_sums` of the chunk's eight powers;
`b17` copies it to table `c` of the buffer by `memmove` (`MemmoveSpec`); `b18` moves on.

- `toE_table`: the table, in `E`, is the model's `PolyEval.new`.
- `copy_word`: a word `memmove` copies.
- `Tabs.keep`: the tables below `c` survive a step that misses them.
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Field.Powers ProverAsm.FieldE ProverX64V3Clmul.KeccakGkr.PolyEvalNew

set_option Elab.async false

@[expose] public section

/-- **After `memset`** (`b13`), chunk `c`: R14 `192 c`, R15 the powers; the slots of `b12` (the
weights' address at 352, `3 c` at 360, `c` at 368); the frame's table zero. -/
structure AtM [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192) (m0 : MachineData)
    (pbuf : BitVec 64) (σc : RtState) (buf : BitVec 64) (c : Nat) (d : MachineData) : Prop where
  I : In rt S σ s m0 pbuf σc d
  r14 : reg d .r14 = BitVec.ofNat 64 (192 * c)
  r15 : reg d .r15 = pbuf
  w16 : KeccakF.WordAt d.dmem (fw m0 16) pbuf
  w24 : KeccakF.WordAt d.dmem (fw m0 24) buf
  w32 : KeccakF.WordAt d.dmem (fw m0 32) (reg m0 .rdx)
  w152 : KeccakF.WordAt d.dmem (fw m0 152) (reg m0 .rdi)
  w160 : KeccakF.WordAt d.dmem (fw m0 160) (reg m0 .rdx)
  w352 : KeccakF.WordAt d.dmem (fw m0 352) (pbuf + BitVec.ofNat 64 (192 * c))
  w360 : KeccakF.WordAt d.dmem (fw m0 360) (BitVec.ofNat 64 (3 * c))
  w368 : KeccakF.WordAt d.dmem (fw m0 368) (BitVec.ofNat 64 c)
  zero : BytesAt d.dmem (fw m0 400) (List.replicate 6144 (UInt8.ofNat 0))
  tabs : Tabs s m0 buf c d.dmem
  buf : BufOk σ m0 pbuf buf σc
  lt : c < nOf m0

/-- **After `byte_sums`** (`b17`), chunk `c` on the weights `w` (`s^(8 c + i)`): R14 `n`, the
frame's table entry `b`'s limb `j` at `400 + 24 b + 8 j`. -/
structure AtT [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192) (m0 : MachineData)
    (pbuf : BitVec 64) (σc : RtState) (buf : BitVec 64) (c : Nat) (w : Nat → F192)
    (d : MachineData) : Prop where
  I : In rt S σ s m0 pbuf σc d
  r14 : reg d .r14 = reg m0 .rdx
  w16 : KeccakF.WordAt d.dmem (fw m0 16) pbuf
  w24 : KeccakF.WordAt d.dmem (fw m0 24) buf
  w32 : KeccakF.WordAt d.dmem (fw m0 32) (reg m0 .rdx)
  w152 : KeccakF.WordAt d.dmem (fw m0 152) (reg m0 .rdi)
  w160 : KeccakF.WordAt d.dmem (fw m0 160) (reg m0 .rdx)
  w360 : KeccakF.WordAt d.dmem (fw m0 360) (BitVec.ofNat 64 (3 * c))
  w368 : KeccakF.WordAt d.dmem (fw m0 368) (BitVec.ofNat 64 c)
  cells : ∀ b < 256, ∀ j < 3, KeccakF.WordAt d.dmem (fw m0 (400 + 24 * b + 8 * j)) (limb (entry w b) j)
  hw : ∀ i < 8, (w i).toE = s.toE ^ (8 * c + i)
  tabs : Tabs s m0 buf c d.dmem
  buf : BufOk σ m0 pbuf buf σc
  lt : c < nOf m0

/-- **After `memmove`** (`b18`), chunk `c` done: RBX the frame's table, R14 `n`, `c` at 368. -/
structure AtV [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192) (m0 : MachineData)
    (pbuf : BitVec 64) (σc : RtState) (buf : BitVec 64) (c : Nat) (d : MachineData) : Prop where
  I : In rt S σ s m0 pbuf σc d
  rbx : reg d .rbx = fw m0 400
  r14 : reg d .r14 = reg m0 .rdx
  w16 : KeccakF.WordAt d.dmem (fw m0 16) pbuf
  w24 : KeccakF.WordAt d.dmem (fw m0 24) buf
  w32 : KeccakF.WordAt d.dmem (fw m0 32) (reg m0 .rdx)
  w152 : KeccakF.WordAt d.dmem (fw m0 152) (reg m0 .rdi)
  w160 : KeccakF.WordAt d.dmem (fw m0 160) (reg m0 .rdx)
  w368 : KeccakF.WordAt d.dmem (fw m0 368) (BitVec.ofNat 64 c)
  tabs : Tabs s m0 buf (c + 1) d.dmem
  buf : BufOk σ m0 pbuf buf σc
  lt : c < nOf m0

end

public section

/-! ## Values -/

theorem c3_eval (x : BitVec 64) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (3 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem shl_eval (x : BitVec 64) {j : Nat} (hc : shiftCount .W64 (BitVec.ofNat 64 j) = j) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 j) = BitVec.ofNat 64 (x.toNat * 2 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]

/-- **A word `memmove` copies**: from `src + o` to `dst + o`. -/
theorem copy_word {d d' : DataMem} {src dst : BitVec 64} {n o : Nat} {v : BitVec 64}
    (hcp : BytesAt d' dst (NativeRustcX64.bytesOf d src n)) (hw : KeccakF.WordAt d (src + BitVec.ofNat 64 o) v)
    (ho : o + 8 ≤ n) : KeccakF.WordAt d' (dst + BitVec.ofNat 64 o) v := by
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  have h1 := hcp (o + i) (by simp [NativeRustcX64.bytesOf]; omega)
  have h2 := hw i (by simp; omega)
  rw [add_ofNat_add'] at h2 ⊢
  rw [h1]
  congr 1
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h2]
  simp

/-- **Table `c` in `E`** is the model's: `byte_sums` of the chunk's powers `s^(8 c + i)`. -/
theorem toE_table {s : F192} {N c : Nat} (hc : c < N) {w : Nat → F192}
    (hw : ∀ i < 8, (w i).toE = s.toE ^ (8 * c + i)) {b : Nat} (hb : b < 256) :
    (entry w b).toE = ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new s.toE N c b := by
  simp only [ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new]
  rw [toE_entry w hb, ProverAsm.Model.KeccakGkr.Clmul.byteSumsR_apply _ hb,
    ProverAsm.Model.KeccakGkr.Clmul.byteSumsR_apply _ hb]
  unfold ProverAsm.Model.KeccakGkr.Clmul.subsetSum
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp only []
  rw [hw i hi, ProverAsm.Model.KeccakGkr.Clmul.powers_getD _ (by omega)]

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc : RtState} {s : F192} {m0 d d' : MachineData}

/-! ## The chunk's scratch in the frame -/

/-- The chunk's scratch (`Scr`) is frame bytes off `In`'s and the loop's words. -/
theorem scr_fw (P : PolyEvalPre rt S σ s m0) {p : BitVec 64} (h : Scr (spOf m0) p) :
    ∃ o, ((40 ≤ o ∧ o < 152) ∨ (168 ≤ o ∧ o < 352) ∨ (424 ≤ o ∧ o < 6544)) ∧ p = fw m0 o := by
  have := P.T'
  have := P.top
  have hsb := stkBase_toNat P
  have e : ∀ o, o < 6600 → spOf m0 + BitVec.ofNat 64 o = fw m0 (8 + o) := fun o _ ↦ by
    rw [spOf_eq, fw_add]
  have hfw : ∀ o, o < 6600 → (fw m0 o).toNat = (rspOf m0).toNat - 6592 + o := fun o ho ↦
    fw_toNat P ho
  have hp : ∀ o, o < 6544 → p.toNat = (rspOf m0).toNat - 6592 + o → p = fw m0 o := fun o ho h ↦
    BitVec.eq_of_toNat_eq (by rw [h, hfw o (by omega)])
  unfold Scr at h
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
    show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl,
    show (416#64 : BitVec 64) = BitVec.ofNat 64 416 from rfl, e 32 (by omega), e 160 (by omega),
    e 416 (by omega)] at h
  rcases h with h | h | h
  · rw [inRange_num (hfw _ (by omega)) (by omega)] at h
    exact ⟨p.toNat - ((rspOf m0).toNat - 6592), by omega, hp _ (by omega) (by omega)⟩
  · rw [inRange_num (hfw _ (by omega)) (by omega)] at h
    exact ⟨p.toNat - ((rspOf m0).toNat - 6592), by omega, hp _ (by omega) (by omega)⟩
  · rw [inRange_num (hfw _ (by omega)) (by omega)] at h
    exact ⟨p.toNat - ((rspOf m0).toNat - 6592), by omega, hp _ (by omega) (by omega)⟩

/-- Frame bytes the chunk does not write. -/
theorem not_scr_fw' (P : PolyEvalPre rt S σ s m0) {o : Nat} (ho : o < 6600)
    (h : o < 40 ∨ (152 ≤ o ∧ o < 168) ∨ (352 ≤ o ∧ o < 424) ∨ 6544 ≤ o) :
    ¬ Scr (spOf m0) (fw m0 o) := fun hs ↦ by
  obtain ⟨o', ho', he⟩ := scr_fw P hs
  have := congrArg BitVec.toNat he
  rw [fw_toNat P ho, fw_toNat P (by omega)] at this
  omega

/-! ## The tables -/

variable {pbuf buf : BitVec 64}

omit [Kraken.Labels] in
/-- A byte of table `k < c`'s entry `b`. -/
theorem tab_byte {c k b i : Nat} (hc : 6144 * c < 2 ^ 64) (hk : k < c) (hb : b < 256) (hi : i < 24) :
    InRange buf (6144 * c) (buf + BitVec.ofNat 64 (6144 * k + 24 * b) + BitVec.ofNat 64 i) := by
  rw [add_ofNat_add']
  exact inRange_add hc (by omega)

/-- **The tables below `c` survive a step** whose writes miss them. -/
theorem Tabs.keep {σc' : RtState} {W' : BitVec 64 → Prop} (hf0 : Fr rt S σ m0 σc d)
    (hb : BufOk σ m0 pbuf buf σc) (hf : Frame rt σc σc' W' (fun _ ↦ False) d d') {c : Nat}
    (hc : c ≤ nOf m0) (hW : ∀ p, W' p → ¬ InRange buf (6144 * c) p) (T : Tabs s m0 buf c d.dmem) :
    Tabs s m0 buf c d'.dmem := by
  have hlive : (buf, 6144 * nOf m0) ∈ σc.live := by rw [hb.1]; exact List.mem_cons_self
  have hlt : 6144 * nOf m0 < 2 ^ 63 := (hf0.2.2.1.2.2 _ hlive).2.2.2.1
  intro k hk b hb'
  obtain ⟨e, he, hv⟩ := T k hk b hb'
  refine ⟨e, keep_f192 hf he fun i hi ↦ ⟨?_, fun h ↦ hW _ h (tab_byte (by omega) hk hb' hi)⟩, hv⟩
  have := tab_byte (buf := buf) (c := nOf m0) (k := k) (b := b) (i := i) (by omega) (by omega) hb' hi
  exact (Frame.live_off hf0 hlive this).1

/-- A byte of the entry's stack is not in the tables' buffer. -/
theorem BufOk.not_stack (P : PolyEvalPre rt S σ s m0) (hb : BufOk σ m0 pbuf buf σc) {c : Nat}
    {p : BitVec 64} (hp : scratchRet m0 (Tb S) p) (hc : c ≤ nOf m0) : ¬ InRange buf (6144 * c) p :=
  fun h ↦ by
    have h' : InRange buf (6144 * nOf m0) p := by unfold InRange at h ⊢; omega
    rw [inRange_eq h'] at hp
    exact not_fresh_stack P hp (hb.2 _ h')

omit [Kraken.Labels] in
/-- An `F192` from its three limbs' words. -/
theorem F192At.of_limbs {dd : DataMem} {a : BitVec 64} {e : F192}
    (h : ∀ j < 3, KeccakF.WordAt dd (a + BitVec.ofNat 64 (8 * j)) (limb e j)) : F192At dd a e := by
  have h0 := h 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  exact ⟨h0, h 1 (by omega), h 2 (by omega)⟩

omit [Kraken.Labels] in
/-- An `F192`'s limb `j`. -/
theorem F192At.limb_at {dd : DataMem} {a : BitVec 64} {e : F192} (h : F192At dd a e) {j : Nat}
    (hj : j < 3) : KeccakF.WordAt dd (a + BitVec.ofNat 64 (8 * j)) (limb e j) := by
  match j, hj with
  | 0, _ => simpa [limb] using h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2

/-- **A runtime function's call from the frame** (`UpToScratch`): its writes `X` and its scratch
stack, the runtime's state kept. -/
theorem upTo_frame (P : PolyEvalPre rt S σ s m0) {c c' : MachineData} (hf0 : Fr rt S σ m0 σc c)
    (hrc : rspOf c = stkBase m0) {Q : MachineData → MachineData → Prop} {X : BitVec 64 → Prop}
    (hup : UpToScratch S Q c c') (hq : ∀ m', Q c m' → SameOutside c.dmem m'.dmem X)
    (hX : ∀ p, X p → ¬ σc.own p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i) :
    Frame rt σc σc (fun p ↦ X p ∨ scratch c S p) (fun _ ↦ False) c c' := by
  obtain ⟨⟨dd, hQ, hdd⟩, hk⟩ := hup
  have hsr : ∀ p, scratch c S p → scratchRet m0 (Tb S) p := fun p hp ↦ by
    have := P.T'
    have hsb := stkBase_toNat P
    rw [scratch_iff (by rw [hrc, hsb]; omega), hrc, hsb] at hp
    rw [scratchRet_iff P.T P.top]
    unfold Tb frameBytes powersFrame
    omega
  refine Frame.of_same hf0.rtAt hk (fun p hp ↦ (hdd p fun h ↦ hp (.inr h)).trans
    (hq _ hQ p fun h ↦ hp (.inl h))) (fun p hp ↦ ?_) fun l hl i hi hp ↦ ?_
  · rcases hp with hp | hp
    · exact (hX p hp).1
    · exact hf0.not_own P (hsr p hp)
  · rcases hp with hp | hp
    · exact (hX _ hp).2 l hl i hi rfl
    · exact not_got P (hsr _ hp) l hl i hi rfl

omit [Kraken.Labels] in
/-- A byte `UpToScratch`'s result holds off the scratch stack. -/
theorem upTo_bytes {c c' : MachineData} {Q : MachineData → MachineData → Prop}
    (hup : UpToScratch S Q c c') {a : BitVec 64} {bs : List UInt8}
    (hq : ∀ m', Q c m' → BytesAt m'.dmem a bs)
    (hns : ∀ i < bs.length, ¬ scratch c S (a + BitVec.ofNat 64 i)) : BytesAt c'.dmem a bs := by
  obtain ⟨⟨dd, hQ, hdd⟩, -⟩ := hup
  exact BytesAt.of_same (hq _ hQ) fun i hi ↦ hdd _ (hns i hi)

omit [Kraken.Labels] in
/-- The registers `UpToScratch`'s result keeps. -/
theorem upTo_saved {c c' : MachineData} {Q : MachineData → MachineData → Prop}
    (hup : UpToScratch S Q c c') (hq : ∀ m', Q c m' → Saved c m') :
    ∀ r, calleeSaved r = true → c'.regs.get64 r = c.regs.get64 r := by
  obtain ⟨⟨dd, hQ, -⟩, -⟩ := hup
  exact (hq _ hQ).1

/-- A `Fresh` byte is not on the frame. -/
theorem fresh_not_fw (P : PolyEvalPre rt S σ s m0) {p : BitVec 64} (hf : Fresh σ m0 p) {a n : Nat}
    (ha : a + n ≤ 6600) : ¬ InRange (fw m0 a) n p := fun h ↦ by
  have hi : (p - fw m0 a).toNat < n := h
  rw [inRange_eq h, fw_add] at hf
  exact not_fresh_stack P (fw_scratchRet P (by omega)) hf

/-- The tables' buffer and `powers`' are apart. -/
theorem BufOk.not_pbuf (hb : BufOk σ m0 pbuf buf σc) (hf0 : Fr rt S σ m0 σc d) (hn : 0 < nOf m0)
    {p : BitVec 64} (hp : InRange buf (6144 * nOf m0) p) : ¬ InRange pbuf (192 * nOf m0) p := by
  have hlive : (buf, 6144 * nOf m0) ∈ σc.live := by rw [hb.1]; exact List.mem_cons_self
  have hlivep : (pbuf, 192 * nOf m0) ∈ σc.live := by
    rw [hb.1]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hap := apart_of_pairwise hf0.2.2.1.2.1 hlive hlivep (fun h ↦ by
    have := congrArg Prod.snd h
    simp only at this
    omega)
  exact not_inRange_of_apart' (hf0.2.2.1.2.2 _ hlive).2.1 (hf0.2.2.1.2.2 _ hlivep).2.1 hap hp

end

/-! ## One chunk -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ σc : RtState} {s : F192} {m0 : MachineData}
  {pbuf buf : BitVec 64}

/-- The runtime's precondition at a call from the frame (RSP at the stack region's base). -/
theorem rtPre_call (P : PolyEvalPre rt S σ s m0) {c : MachineData} (hf : Fr rt S σ m0 σc c)
    (hrc : rspOf c = stkBase m0) : RtPre rt S σc c := by
  have h0 : RtPre rt (S + 160 + 6592) σ m0 := by
    rw [show S + 160 + 6592 = S + frameBytes + powersFrame by unfold frameBytes powersFrame; omega]
    exact P.rt
  exact RtPre.mono (RtPre.at_frame h0 hf (fun _ h ↦ h.elim) (by rw [hrc]; rfl)) (by omega)

theorem rsp_call {ret : BitVec 64} {S' : SState} {d d' : MachineData}
    (hm : Match (fEnv m0 d ret) S' d') (h : S'.reg .rsp = some (.ptr 0 0)) :
    rspOf d' = stkBase m0 := by
  have := reg_fw (o := 0) hm h
  rw [show fw m0 0 = stkBase m0 by simp [fw]] at this
  exact this

/-- **`b12` and `memset`**: chunk `c`'s slots, the frame's table zeroed. -/
theorem memset_step (hp : Placed code k) (hdk : DfKept) (hset : MemsetSpec S)
    (P : PolyEvalPre rt S σ s m0) {c : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (A : AtC rt S σ s m0 pbuf σc buf c st.data)
    {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + b13Offset) → AtM rt S σ s m0 pbuf σc buf c st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hT := P.T'
  have hsb := stkBase_toNat P
  have hn8 : nOf m0 < 2 ^ 50 := P.n
  have hlt := A.lt
  have I := A.I
  have hlivep : (pbuf, 192 * nOf m0) ∈ σc.live := by
    rw [A.buf.1]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hk12 : b12.IsInfixAt Host.prog (k + b12Offset) := b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := fEnv_wf (ret := (Host.addrOf (k + b12Offset + b12.length)).toBitVec) P I.fr.1
  refine I.run hdk P hpc hk12 p12.run (ret := (Host.addrOf (k + b12Offset + b12.length)).toBitVec)
    (fun _ _ ↦ rfl) fun c1 hm1 hpc1 hdf1 ↦ ?_
  rw [p12_exit] at hpc1
  obtain ⟨hr_sp, hr_di, hr_si, hr_dx, hr_14, hr_15, hr_bx⟩ := p12_regs
  obtain ⟨hfb, hWb⟩ := I.block P hm1 (by rw [p12_mem]; decide)
  have hfr1 : Fr rt S σ m0 σc c1.data := I.fr.step hfb fun p h ↦ (hWb p h).1
  have hrc : rspOf c1.data = stkBase m0 := rsp_call hm1 hr_sp
  -- The slots' values.
  have hrax : (fEnv m0 st.data (Host.addrOf (k + b12Offset + b12.length)).toBitVec).regs .rax =
      BitVec.ofNat 64 c := A.rax
  have hc3 : c3.eval (fEnv m0 st.data (Host.addrOf (k + b12Offset + b12.length)).toBitVec) =
      BitVec.ofNat 64 (3 * c) := by
    simp only [Sym.eval]
    rw [hrax, c3_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h192 : (Sym.bin .shl .W64 c3 (.lit 6)).eval
      (fEnv m0 st.data (Host.addrOf (k + b12Offset + b12.length)).toBitVec) =
      BitVec.ofNat 64 (192 * c) := by
    simp only [Sym.eval]
    rw [hrax, c3_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), shl_eval _ (by decide),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    congr 1
    omega
  have hp16 : (fEnv m0 st.data (Host.addrOf (k + b12Offset + b12.length)).toBitVec).load 0 16 8 =
      pbuf := word_load A.w16
  have hwS : wS.eval (fEnv m0 st.data (Host.addrOf (k + b12Offset + b12.length)).toBitVec) =
      pbuf + BitVec.ofNat 64 (192 * c) := by
    simp only [Sym.eval] at h192 ⊢
    rw [hp16, h192]
    simp only [BinOp.apply, low_W64, ext_W64]
  have w352 := hwS ▸ word_write hm1 (o := 352) (v := wS) (by omega) (by rw [p12_mem]; decide)
  have w360 := hc3 ▸ word_write hm1 (o := 360) (v := c3) (by omega) (by rw [p12_mem]; decide)
  have w368 : KeccakF.WordAt c1.data.dmem (fw m0 368) (BitVec.ofNat 64 c) :=
    hrax ▸ word_write hm1 (o := 368) (v := .reg .rax) (by omega) (by rw [p12_mem]; decide)
  have hwa : ∀ {o v}, o + 8 ≤ 6600 → p12.out.mem.all (fun w ↦ w.r == 0 &&
      (decide (w.off + w.n ≤ o) || decide (o + 8 ≤ w.off))) = true →
      KeccakF.WordAt st.data.dmem (fw m0 o) v → KeccakF.WordAt c1.data.dmem (fw m0 o) v :=
    fun h1 h2 hw ↦ word_after hm1 hwf h1 h2 hw
  -- `memset(rsp + 392, 0, 6144)`.
  have hrdi : reg c1.data .rdi = fw m0 400 := (hm1.regs .rdi _ hr_di).trans A.rbx
  have hrsi : reg c1.data .rsi = 0#64 := hm1.regs .rsi _ hr_si
  have hrdx : reg c1.data .rdx = BitVec.ofNat 64 6144 := hm1.regs .rdx _ hr_dx
  have hpre := rtPre_call P hfr1 hrc
  have hmpre : MemsetPre c1.data := by
    refine ⟨StackOk.mono hpre.1 (by omega), ?_, ?_, ?_⟩ <;> simp only [hrdi, hrdx, BitVec.toNat_ofNat]
    · exact fun i hi ↦ by rw [fw_add]; exact fw_mapped P hfr1.1 (by omega)
    · unfold NoWrap; rw [fw_toNat P (by omega)]; have := P.top; omega
    · unfold Apart; rw [fw_toNat P (by omega), hrc, hsb]; omega
  refine call_then hpc1 hset ⟨hmpre, StackOk.mono hpre.1 (by omega), hdf1⟩
    fun st2 hpc2 hrsp2 ⟨hup, hdf2⟩ ↦ ?_
  have hfm : Frame rt σc σc (fun p ↦ InRange (fw m0 400) 6144 p ∨ scratch c1.data S p)
      (fun _ ↦ False) c1.data st2.data := by
    refine upTo_frame P hfr1 hrc hup (fun m' hq ↦ by
      have := hq.2.2.1; rwa [hrdi, hrdx, BitVec.toNat_ofNat] at this) fun p hp ↦ ?_
    have hp' : scratchRet m0 (Tb S) p := by
      rw [inRange_eq hp]; exact fw_add (m0 := m0) 400 _ ▸ fw_scratchRet P (by unfold InRange at hp; omega)
    exact ⟨hfr1.not_own P hp', fun l hl i hi he ↦ not_got P hp' l hl i hi he⟩
  have hsv := upTo_saved hup fun _ hq ↦ hq.2.2.2
  have hW : ∀ p, (fun p ↦ Written (fEnv m0 st.data (Host.addrOf (k + b12Offset + b12.length)).toBitVec)
      p12.out p ∨ (InRange (fw m0 400) 6144 p ∨ scratch c1.data S p)) p →
      Wr S σ m0 p ∧ Avoid m0 pbuf p := by
    rintro p (hp | hp | hp)
    · exact hWb p hp
    · have hi : (p - fw m0 400).toNat < 6144 := hp
      rw [inRange_eq hp, fw_add]
      exact I.avoid_fw P (by omega)
    · exact I.avoid_call P hrc hp
  have I2 : In rt S σ s m0 pbuf σc st2.data :=
    I.step P ((hfb.trans hfm).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id) hW
      (by rw [hrsp2, hrc, stk8]) hdf2 fun _ ↦ hlivep
  have hkm : ∀ {o v}, o + 8 ≤ 376 → KeccakF.WordAt c1.data.dmem (fw m0 o) v →
      KeccakF.WordAt st2.data.dmem (fw m0 o) v := fun ho hw ↦
    keep_fw P hfr1 hfm (by omega) (fun i hi h ↦ h.elim (fw_notin P (by decide) (by decide)
      (by omega) (by omega)) (not_scr_fw P hrc (by rw [hsb]; omega) (by omega))) hw
  have hzero : BytesAt st2.data.dmem (fw m0 400) (List.replicate 6144 (UInt8.ofNat 0)) := by
    refine upTo_bytes hup (fun m' hq ↦ ?_) fun i hi ↦ ?_
    · have := hq.2.1
      rwa [hrdi, hrdx, hrsi, BitVec.toNat_ofNat] at this
    · rw [fw_add]; exact not_scr_fw P hrc (by rw [hsb]; omega) (by rw [List.length_replicate] at hi; omega)
  have htabs : Tabs s m0 buf c st2.data.dmem := by
    refine Tabs.keep hfr1 A.buf hfm hlt.le (fun p hp ↦ ?_) (Tabs.keep I.fr A.buf hfb hlt.le
      (fun p hp ↦ ?_) A.tabs)
    · rcases hp with hp | hp
      · have hi : (p - fw m0 400).toNat < 6144 := hp
        rw [inRange_eq hp, fw_add]
        exact A.buf.not_stack P (fw_scratchRet P (by omega)) hlt.le
      · exact A.buf.not_stack P (scratch_ret P (scratch_call P hrc hp)) hlt.le
    · obtain ⟨o, ho, rfl⟩ := written_okW P (by rw [p12_mem]; decide) hp
      exact A.buf.not_stack P (fw_scratchRet P (by omega)) hlt.le
  have hreg : ∀ r, calleeSaved r = true → reg st2.data r = reg c1.data r := hsv
  refine cont st2 (by rw [hpc2, Nat.add_assoc, b12_next])
    ⟨I2, ?_, ?_, hkm (by omega) (hwa (by omega) (by rw [p12_mem]; decide) A.w16),
      hkm (by omega) (hwa (by omega) (by rw [p12_mem]; decide) A.w24),
      hkm (by omega) (hwa (by omega) (by rw [p12_mem]; decide) A.w32),
      hkm (by omega) (hwa (by omega) (by rw [p12_mem]; decide) A.w152),
      hkm (by omega) (hwa (by omega) (by rw [p12_mem]; decide) A.w160),
      hkm (by omega) w352, hkm (by omega) w360, hkm (by omega) w368, hzero, htabs, A.buf, hlt⟩
  · rw [hreg .r14 rfl]; exact (hm1.regs .r14 _ hr_14).trans h192
  · rw [hreg .r15 rfl]; exact (hm1.regs .r15 _ hr_15).trans hp16

/-- The chunk's frame (`frameSize` bytes from RSP) is on the entry's stack. -/
theorem frame_stack (P : PolyEvalPre rt S σ s m0) {q : BitVec 64} (hq : InRange (spOf m0) frameSize q) :
    scratchRet m0 (Tb S) q := by
  have := P.T'
  have := P.top
  rw [spOf_eq, inRange_num (fw_toNat P (by omega)) (by unfold frameSize; omega)] at hq
  rw [scratchRet_iff P.T P.top]
  unfold frameSize at hq
  unfold Tb frameBytes powersFrame
  omega

/-- **`byte_sums`** (`chunk_spec`) on the chunk's eight powers. -/
theorem chunk_step (hp : Placed code k) (P : PolyEvalPre rt S σ s m0) {c : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b13Offset)) (M : AtM rt S σ s m0 pbuf σc buf c st.data)
    {R : MachineState → Prop}
    (cont : ∀ st w, st.pc = Host.addrOf (k + b17Offset) → AtT rt S σ s m0 pbuf σc buf c w st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hT := P.T'
  have htop := P.top
  have I := M.I
  have hlt := M.lt
  have hn : 0 < nOf m0 := by omega
  have hlivep := I.plive hn
  obtain ⟨hpm, hpnw, -, hp63⟩ := I.fr.2.2.1.2.2 _ hlivep
  simp only at hpm hpnw hp63
  unfold NoWrap at hpnw
  -- The chunk's weights: powers `8 c` to `8 c + 7`.
  have hex : ∀ i, ∃ e : F192, i < 8 → F192At st.data.dmem (pbuf + BitVec.ofNat 64 (24 * (8 * c + i))) e ∧
      e.toE = s.toE ^ (8 * c + i) := fun i ↦ by
    by_cases hi : i < 8
    · obtain ⟨e, h⟩ := I.pel (8 * c + i) (by omega)
      exact ⟨e, fun _ ↦ h⟩
    · exact ⟨⟨0, 0, 0⟩, fun h ↦ absurd h hi⟩
  choose w hw using hex
  have hrsp := I.rsp
  have hwb : wBase st.data = pbuf + BitVec.ofNat 64 (192 * c) := by
    unfold wBase; rw [M.r15, M.r14]
  have hsp : ∀ o, o < 6592 → rspOf st.data + BitVec.ofNat 64 o = fw m0 (8 + o) := fun o _ ↦ by
    rw [hrsp, spOf_eq, fw_add]
  obtain ⟨d, pc⟩ := st
  simp only at hpc hwb hsp hrsp hw M I
  subst hpc
  have P' : ChunkPre w (reg m0 .rdx) d := {
    noWrap := by rw [hrsp, spOf_eq, fw_toNat P (by omega)]; unfold frameSize; omega
    mapped := fun i hi ↦ by
      unfold frameSize at hi
      rw [hsp i (by omega)]; exact fw_mapped P I.fr.1 (by omega)
    wNoWrap := by rw [hwb, toNat_add_of_lt (by omega)]; omega
    wMapped := fun i hi ↦ by rw [hwb, add_ofNat_add']; exact hpm _ (by omega)
    apart := by
      have := apart_of_notIn (a := rspOf d) (n := frameSize) (b := wBase d) (n' := 192)
        (by decide) (by decide) (by unfold NoWrap frameSize; rw [hrsp, spOf_eq, fw_toNat P (by omega)]; omega)
        fun i hi h ↦ ?_
      · exact this
      rw [hrsp] at h
      have hst := frame_stack P h
      rw [hwb, add_ofNat_add'] at hst
      exact not_fresh_stack P hst (I.pfresh hn _ (by omega))
    p8 := by rw [hsp 8 (by omega), M.r15]; exact M.w16
    w344 := by rw [hsp 344 (by omega), hwb]; exact M.w352
    n152 := by rw [hsp 152 (by omega)]; exact M.w160
    zero := fun j hj i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [cellAt, hsp _ (by omega), fw_add,
        show 8 + (392 + 24 * 0 + 8 * j) + i = 400 + (8 * j + i) by omega, ← fw_add,
        M.zero (8 * j + i) (by rw [List.length_replicate]; omega), List.getElem_replicate,
        List.getElem_map, List.getElem_range]
      unfold byteOf
      simp
    wts := fun i hi j hj ↦ by
      have := F192At.limb_at (hw i hi).1 hj
      rw [add_ofNat_add', show 24 * (8 * c + i) + 8 * j = 192 * c + (24 * i + 8 * j) by ring] at this
      rw [hwb, add_ofNat_add']
      exact this }
  refine chunk_spec hp P' fun st3 hpc3 T hr14 ↦ ?_
  have hScr : ∀ p, Scr (rspOf d) p → scratchRet m0 (Tb S) p ∧ Wr S σ m0 p ∧ Avoid m0 pbuf p :=
    fun p hp' ↦ by
      rw [hrsp] at hp'
      obtain ⟨o, ho, rfl⟩ := scr_fw P hp'
      exact ⟨fw_scratchRet P (by omega), I.avoid_fw P (by omega)⟩
  have hfc : Frame rt σc σc (Scr (rspOf d)) (fun _ ↦ False) d st3.data :=
    Frame.of_same I.fr.rtAt T.kept T.same (fun p hp' ↦ I.fr.not_own P (hScr p hp').1)
      fun l hl i hi hp' ↦ not_got P (hScr _ hp').1 l hl i hi rfl
  have hkw : ∀ {o v}, o + 8 ≤ 6600 → (∀ i < 8, o + i < 40 ∨ (152 ≤ o + i ∧ o + i < 168) ∨
      (352 ≤ o + i ∧ o + i < 424) ∨ 6544 ≤ o + i) → KeccakF.WordAt d.dmem (fw m0 o) v →
      KeccakF.WordAt st3.data.dmem (fw m0 o) v := fun ho h hw' ↦
    T.word hw' fun i hi ↦ by rw [hrsp, fw_add]; exact not_scr_fw' P (by omega) (h i hi)
  refine cont st3 w hpc3 ⟨I.step P hfc (fun p hp' ↦ (hScr p hp').2) (T.rsp.trans hrsp)
      (T.df.trans I.df) fun _ ↦ hlivep, hr14,
    hkw (by omega) (by omega) M.w16, hkw (by omega) (by omega) M.w24, hkw (by omega) (by omega) M.w32,
    hkw (by omega) (by omega) M.w152, hkw (by omega) (by omega) M.w160,
    hkw (by omega) (by omega) M.w360, hkw (by omega) (by omega) M.w368, fun b hb j hj ↦ ?_,
    fun i hi ↦ (hw i hi).2,
    Tabs.keep I.fr M.buf hfc hlt.le (fun p hp' ↦ M.buf.not_stack P (hScr p hp').1 hlt.le) M.tabs,
    M.buf, hlt⟩
  have := T.cells b hb j hj
  rwa [cellAt, hsp _ (by omega), show 8 + (392 + 24 * b + 8 * j) = 400 + 24 * b + 8 * j by omega]
    at this

/-- **`b17` and `memmove`**: the frame's table copied to table `c` of the buffer. -/
theorem memmove_step (hp : Placed code k) (hdk : DfKept) (hmove : MemmoveSpec S)
    (P : PolyEvalPre rt S σ s m0) {c : Nat} {w : Nat → F192} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b17Offset)) (T : AtT rt S σ s m0 pbuf σc buf c w st.data)
    {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + b18Offset) → AtV rt S σ s m0 pbuf σc buf c st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hT := P.T'
  have hsb := stkBase_toNat P
  have hn8 : nOf m0 < 2 ^ 50 := P.n
  have I := T.I
  have hlt := T.lt
  have hn : 0 < nOf m0 := by omega
  have hlivep := I.plive hn
  have hlive : (buf, 6144 * nOf m0) ∈ σc.live := by rw [T.buf.1]; exact List.mem_cons_self
  obtain ⟨hbm, hbnw, -, hb63⟩ := I.fr.2.2.1.2.2 _ hlive
  simp only at hbm hbnw hb63
  unfold NoWrap at hbnw
  have hk17 : b17.IsInfixAt Host.prog (k + b17Offset) := b17_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := fEnv_wf (ret := (Host.addrOf (k + b17Offset + b17.length)).toBitVec) P I.fr.1
  refine I.run hdk P hpc hk17 p17.run (ret := (Host.addrOf (k + b17Offset + b17.length)).toBitVec)
    (fun _ _ ↦ rfl) fun c4 hm4 hpc4 hdf4 ↦ ?_
  rw [p17_exit] at hpc4
  obtain ⟨hr_sp, hr_di, hr_si, hr_dx, hr_bx, hr_14⟩ := p17_regs
  obtain ⟨hfb, hWb⟩ := I.block P hm4 (by rw [p17_mem]; decide)
  have hfr4 : Fr rt S σ m0 σc c4.data := I.fr.step hfb fun p h ↦ (hWb p h).1
  have hrc : rspOf c4.data = stkBase m0 := rsp_call hm4 hr_sp
  -- The destination: table `c` of the buffer.
  have hrdi : reg c4.data .rdi = buf + BitVec.ofNat 64 (6144 * c) := by
    show c4.data.regs.get64 .rdi = _
    rw [hm4.regs .rdi _ hr_di]
    simp only [Sym.eval]
    rw [word_load T.w24, word_load T.w360, shl_eval _ (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 3 * c * 2 ^ 11 = 6144 * c by ring]
  have hrsi : reg c4.data .rsi = fw m0 400 := reg_fw (o := 400) hm4 hr_si
  have hrdx : reg c4.data .rdx = BitVec.ofNat 64 6144 := hm4.regs .rdx _ hr_dx
  have hdst : ∀ {q}, InRange (buf + BitVec.ofNat 64 (6144 * c)) 6144 q →
      ∃ i < 6144, q = buf + BitVec.ofNat 64 (6144 * c + i) := fun {q} h ↦
    ⟨_, h, by rw [← add_ofNat_add']; exact inRange_eq h⟩
  have hbin : ∀ i < 6144, InRange buf (6144 * nOf m0) (buf + BitVec.ofNat 64 (6144 * c + i)) :=
    fun i hi ↦ inRange_add (by omega) (by omega)
  have hdfr : ∀ {q}, InRange (buf + BitVec.ofNat 64 (6144 * c)) 6144 q → Fresh σ m0 q ∧
      InRange buf (6144 * nOf m0) q := fun h ↦ by
    obtain ⟨i, hi, rfl⟩ := hdst h
    exact ⟨T.buf.2 _ (by omega), hbin i hi⟩
  have hpre := rtPre_call P hfr4 hrc
  have hdnw : NoWrap (buf + BitVec.ofNat 64 (6144 * c)) 6144 := by
    unfold NoWrap; rw [toNat_add_of_lt (by omega)]; omega
  have hmpre : MemmovePre S c4.data := by
    refine ⟨hpre.1, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hrdi, hrsi, hrdx, BitVec.toNat_ofNat]
    · exact fun i hi ↦ by
        have hi' : i < 6144 := hi
        rw [add_ofNat_add']
        exact hfb.1 _ (fun h ↦ h.elim (I.fr.2.2.1.1 _ hlive (6144 * c + i) (by simp only; omega)) id)
          (hbm _ (by omega))
    · exact fun i hi ↦ by rw [fw_add]; exact fw_mapped P hfr4.1 (by omega)
    · exact hdnw
    · unfold NoWrap; rw [fw_toNat P (by omega)]; have := P.top; omega
    · refine apart_of_notIn (by decide) (by decide) hdnw fun i hi h ↦ ?_
      rw [hrc, show stkBase m0 + BitVec.ofNat 64 i = fw m0 i from rfl] at h
      exact not_fresh_stack P (fw_scratchRet P (by omega)) (hdfr h).1
  refine call_then hpc4 hmove ⟨hmpre, hdf4⟩ fun st5 hpc5 hrsp5 ⟨hup, hdf5⟩ ↦ ?_
  have hfm : Frame rt σc σc (fun p ↦ InRange (buf + BitVec.ofNat 64 (6144 * c)) 6144 p ∨
      scratch c4.data S p) (fun _ ↦ False) c4.data st5.data := by
    refine upTo_frame P hfr4 hrc hup (fun m' hq ↦ by
      have := hq.2.2.1; rwa [hrdi, hrdx, BitVec.toNat_ofNat] at this) fun p hp ↦ ?_
    have := Frame.live_off hfr4 hlive (hdfr hp).2
    exact ⟨this.1, fun l hl i hi he ↦ this.2 l hl i hi he⟩
  have hsv := upTo_saved hup fun _ hq ↦ hq.2.2.2
  have hW : ∀ p, (fun p ↦ Written (fEnv m0 st.data (Host.addrOf (k + b17Offset + b17.length)).toBitVec)
      p17.out p ∨ (InRange (buf + BitVec.ofNat 64 (6144 * c)) 6144 p ∨ scratch c4.data S p)) p →
      Wr S σ m0 p ∧ Avoid m0 pbuf p := by
    rintro p (hp' | hp' | hp')
    · exact hWb p hp'
    · obtain ⟨hf, hin⟩ := hdfr hp'
      exact ⟨.inr (.inr hf), fresh_not_fw P hf (by decide), fresh_not_fw P hf (by decide),
        T.buf.not_pbuf I.fr hn hin⟩
    · exact I.avoid_call P hrc hp'
  have I5 : In rt S σ s m0 pbuf σc st5.data :=
    I.step P ((hfb.trans hfm).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id) hW
      (by rw [hrsp5, hrc, stk8]) hdf5 fun _ ↦ hlivep
  -- The frame's words.
  have hnd : ∀ x, x < 6600 → ¬ InRange (buf + BitVec.ofNat 64 (6144 * c)) 6144 (fw m0 x) := fun x hx h ↦
    not_fresh_stack P (fw_scratchRet P hx) (hdfr h).1
  have hkm : ∀ {o v}, o + 8 ≤ 6600 → p17.out.mem.all (fun w ↦ w.r == 0 &&
      (decide (w.off + w.n ≤ o) || decide (o + 8 ≤ w.off))) = true →
      KeccakF.WordAt st.data.dmem (fw m0 o) v → KeccakF.WordAt st5.data.dmem (fw m0 o) v :=
    fun ho hall hw' ↦ keep_fw P hfr4 hfm ho (fun i hi h ↦ h.elim (hnd _ (by omega))
      (not_scr_fw P hrc (by rw [hsb]; omega) (by omega))) (word_after hm4 hwf ho hall hw')
  -- The copy.
  have hcopy : BytesAt st5.data.dmem (buf + BitVec.ofNat 64 (6144 * c))
      (NativeRustcX64.bytesOf c4.data.dmem (fw m0 400) 6144) := by
    refine upTo_bytes hup (fun m' hq ↦ ?_) fun i hi ↦ ?_
    · have := hq.2.1; rwa [hrdi, hrsi, hrdx, BitVec.toNat_ofNat] at this
    · have hi' : i < 6144 := by simpa [NativeRustcX64.bytesOf] using hi
      intro h
      have := not_fresh_stack P (scratch_ret P (scratch_call P hrc h))
      rw [add_ofNat_add'] at this
      exact this (T.buf.2 _ (by omega))
  have hcell : ∀ b < 256, ∀ j < 3, KeccakF.WordAt c4.data.dmem
      (fw m0 400 + BitVec.ofNat 64 (24 * b + 8 * j)) (limb (entry w b) j) := fun b hb j hj ↦ by
    rw [fw_add, ← Nat.add_assoc]
    refine word_after hm4 hwf (by omega) ?_ (T.cells b hb j hj)
    rw [p17_mem]
    simp only [List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true, Bool.true_and,
      Bool.or_eq_true, decide_eq_true_eq]
    left; omega
  have htabs : Tabs s m0 buf (c + 1) st5.data.dmem := by
    have hold : Tabs s m0 buf c st5.data.dmem := by
      refine Tabs.keep hfr4 T.buf hfm hlt.le (fun p hp' ↦ ?_) (Tabs.keep I.fr T.buf hfb hlt.le
        (fun p hp' ↦ ?_) T.tabs)
      · rcases hp' with hp' | hp'
        · obtain ⟨i, hi, rfl⟩ := hdst hp'
          intro h
          have : (buf + BitVec.ofNat 64 (6144 * c + i) - buf).toNat < 6144 * c := h
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)] at this
          omega
        · exact T.buf.not_stack P (scratch_ret P (scratch_call P hrc hp')) hlt.le
      · obtain ⟨o, ho, rfl⟩ := written_okW P (by rw [p17_mem]; decide) hp'
        exact T.buf.not_stack P (fw_scratchRet P (by omega)) hlt.le
    intro k hk b hb
    by_cases hkc : k < c
    · exact hold k hkc b hb
    have hkc' : k = c := by omega
    subst hkc'
    refine ⟨entry w b, F192At.of_limbs fun j hj ↦ ?_, toE_table hlt T.hw hb⟩
    rw [add_ofNat_add', show 6144 * k + 24 * b + 8 * j = 6144 * k + (24 * b + 8 * j) by ring,
      ← add_ofNat_add']
    exact copy_word hcopy (hcell b hb j hj) (by omega)
  refine cont st5 (by rw [hpc5, Nat.add_assoc, b17_next])
    ⟨I5, ?_, ?_, hkm (by omega) (by rw [p17_mem]; decide) T.w16,
      hkm (by omega) (by rw [p17_mem]; decide) T.w24, hkm (by omega) (by rw [p17_mem]; decide) T.w32,
      hkm (by omega) (by rw [p17_mem]; decide) T.w152, hkm (by omega) (by rw [p17_mem]; decide) T.w160,
      hkm (by omega) (by rw [p17_mem]; decide) T.w368, htabs, T.buf, hlt⟩
  · exact (hsv .rbx rfl).trans (reg_fw (o := 400) hm4 hr_bx)
  · exact (hsv .r14 rfl).trans ((hm4.regs .r14 _ hr_14 : reg c4.data .r14 = reg st.data .r14).trans T.r14)

/-- **`b18`**: the next chunk at `b12`, or after the last the end `b19`. -/
theorem next_step (hp : Placed code k) (hdk : DfKept) (P : PolyEvalPre rt S σ s m0) {c : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b18Offset))
    (V : AtV rt S σ s m0 pbuf σc buf c st.data) {R : MachineState → Prop}
    (hnext : ∀ st, st.pc = Host.addrOf (k + b12Offset) →
      AtC rt S σ s m0 pbuf σc buf (c + 1) st.data → Eventually (step1 Host.exe) R st)
    (hend : ∀ st, st.pc = Host.addrOf (k + b19Offset) →
      Ed rt S σ s m0 pbuf σc buf (reg m0 .rdx) st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hn8 : nOf m0 < 2 ^ 50 := P.n
  have hlt := V.lt
  have I := V.I
  have hk18 : b18.IsInfixAt Host.prog (k + b18Offset) := b18_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := fEnv_wf (ret := 0) P I.fr.1
  refine I.run hdk P hpc hk18 p18.run (ret := 0) (fun _ h ↦ by rw [p18_exit] at h; cases h)
    fun st6 hm6 hpc6 hdf6 ↦ ?_
  rw [p18_exit] at hpc6
  obtain ⟨hr_sp, hr_ax, hr_bx, hr_14⟩ := p18_regs
  have hd6 : st6.data.dmem = st.data.dmem := hm6.dmem_eq hwf p18_mem
  have I6 := I.after P hm6 (by rw [p18_mem]; rfl) (rsp_fw8 hm6 hr_sp) hdf6
  have hw : ∀ {o v}, KeccakF.WordAt st.data.dmem (fw m0 o) v →
      KeccakF.WordAt st6.data.dmem (fw m0 o) v := fun h ↦ by rw [hd6]; exact h
  have h368 : (fEnv m0 st.data 0).load 0 368 8 = BitVec.ofNat 64 c := word_load V.w368
  have hc1 : BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hr14 : reg st6.data .r14 = reg m0 .rdx := (hm6.regs .r14 _ hr_14).trans V.r14
  have hrax : reg st6.data .rax = BitVec.ofNat 64 (c + 1) := by
    show st6.data.regs.get64 .rax = _
    rw [hm6.regs .rax _ hr_ax]
    simp only [Sym.eval]
    rw [h368, hc1]
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc6
  rw [h368, hc1, show (fEnv m0 st.data 0).regs .r14 = reg st.data .r14 from rfl, V.r14] at hpc6
  by_cases hlast : c + 1 = nOf m0
  · have he : BitVec.ofNat 64 (c + 1) = reg m0 .rdx := by
      rw [hlast]; simp
    rw [he] at hpc6
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc6
    refine hend st6 (by rw [hpc6, Nat.add_assoc, b18_next])
      ⟨I6, hr14, hw V.w24, hw V.w32, hw V.w152, ?_, .inr ⟨by omega, rfl, V.buf⟩⟩
    rw [← hlast, hd6]
    exact V.tabs
  · have hne : (BitVec.ofNat 64 (c + 1) == reg m0 .rdx) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact hlast this
    rw [hne] at hpc6
    simp only [Bool.not_false, ↓reduceIte] at hpc6
    refine hnext st6 (by rw [hpc6, hp.label label_9_at, label_9_eq])
      ⟨I6, hrax, (hm6.regs .rbx _ hr_bx).trans V.rbx, hr14, hw V.w16, hw V.w24, hw V.w32,
        hw V.w152, hw V.w160, by rw [hd6]; exact V.tabs, V.buf, by omega⟩

/-- **The chunks**: from chunk `c` at `b12`, the end `b19` with all tables. -/
theorem loop (hp : Placed code k) (hdk : DfKept) (hset : MemsetSpec S) (hmove : MemmoveSpec S)
    (P : PolyEvalPre rt S σ s m0) {R : MachineState → Prop}
    (hend : ∀ st, st.pc = Host.addrOf (k + b19Offset) →
      Ed rt S σ s m0 pbuf σc buf (reg m0 .rdx) st.data → Eventually (step1 Host.exe) R st) :
    ∀ j c (st : MachineState), nOf m0 - c = j → st.pc = Host.addrOf (k + b12Offset) →
      AtC rt S σ s m0 pbuf σc buf c st.data → Eventually (step1 Host.exe) R st := by
  intro j
  induction j with
  | zero => intro c st hj _ A; have := A.lt; omega
  | succ j ih =>
    intro c st hj hpc A
    exact memset_step hp hdk hset P hpc A fun st2 hpc2 M ↦
      chunk_step hp P hpc2 M fun st3 w hpc3 T ↦
        memmove_step hp hdk hmove P hpc3 T fun st5 hpc5 V ↦
          next_step hp hdk P hpc5 V (fun st6 hpc6 A' ↦ ih (c + 1) st6 (by omega) hpc6 A') hend

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
