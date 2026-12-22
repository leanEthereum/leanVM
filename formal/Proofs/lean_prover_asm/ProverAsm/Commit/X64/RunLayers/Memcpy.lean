module

public import ProverAsm.Commit.X64.RunLayers.Layout

/-!
# What the closures of `run_layers` share: a row's tail through the frame

A row's tail of fewer lanes than a vector goes through a 32-byte buffer in the frame (region `4`,
offset `bo`, past the 8 bytes a call's return address takes): a leaf zeroes the buffer and calls `memcpy` to copy the tail there (`memcpy_to_buf`),
the vector code reads and writes the buffer, and a leaf calls `memcpy` to copy it back to the block
(`memcpy_to_blk`). The tail's source is any `L` bytes off the stack: a row of the block or of the
source's block.

From the loops on, the block is outer memory and the heap (`OutBlk`).
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-- The outer memory from the loops on: the stack below a frame of `fsz` bytes, and the block, `n`
bytes at `bl`. -/
def OutBlk (fsz S : Nat) (bl : BitVec 64) (n : Nat) (m0 : MachineData) (x : BitVec 64) : Prop :=
  Out fsz S m0 x ∨ InRange bl n x

/-- The heap from the loops on: the block. -/
abbrev HBlk (bl : BitVec 64) (n : Nat) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ x => InRange bl n x

/-- The writes of a leaf that calls. -/
theorem writes_of_callOk2 [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim clim cp : List (Nat × Nat × Nat)} (h : callOk2 σ res resM A B p Sy lim clim cp = true) :
    writesWithin Sy lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

section
variable [Host] {α : Type} {pre : Nat → α → MachineData → Prop} {tab : Label}
  {envP self blk : α → BitVec 64} {N be bP : α → Nat} {cells : α → List (BitVec 64 × BitVec 64)}
  {cellRegions offs : α → List (BitVec 64 × Nat)}
  [hL : Layout pre tab envP self blk N be bP cells cellRegions offs]
  {smin fsz : Nat} [hF : Frame smin fsz] {k S : Nat} {a : α} {m0 : MachineData}
include hL

/-- **A leaf's call of `memcpy` into the frame's buffer** at offset `bo`, to a cut `B`: the leaf
zeroes the buffer's 32 bytes, then `memcpy` copies `L ≤ 32` bytes at `x`, off the stack, there.
`B`'s new regions, aliases and bounds given its base and that memory stays mapped; its facts given
the block as before the call
and the buffer: the bytes at `x` before the call, then zeros. -/
theorem memcpy_to_buf {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + fsz + 80 ≤ S)
    (h : pre S a m0) (hS : smin ≤ S) {bo : Nat} (hbo : 8 ≤ bo ∧ bo + 32 ≤ fsz) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a)) A P g st)
    (hb : CutBase S (blk a) (8 * be a) m0 st.data)
    (h4 : (A.regions g)[4]? = some (fBase fsz m0, fsz))
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬Out fsz S m0 (b + BitVec.ofNat 64 i))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i0 : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i0)) (hBi : B.i = i0)
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B p Sy lim [(4, bo, bo + 32)] [] = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange (blk a) (8 * be a) x ∨ scratch m0 S x)
    (hcov : ∀ d2 : MachineData, ∀ x,
      InLim (A.envAt k g st.data) (A.dirty ++ lim ++ [(4, bo, bo + 32)]) x →
      InLim (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) B.dirty x ∨
        InRange (blk a) (8 * be a) x)
    (hB : ∀ d2 : MachineData, CutBase S (blk a) (8 * be a) m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutBlk fsz S (blk a) (8 * be a) m0) B (gC σ [] [] (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2))
    {src len : Sym} (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some (.ptr 4 bo))
    (hrsi : Sy.reg .rsi = some src) (hrdx : Sy.reg .rdx = some len)
    (hzw : ∀ t < 4, ∀ u < 8, findWrite 4 (bo + 8 * t + u) Sy.mem = some (.lit 0, u))
    {x : BitVec 64} {L : Nat} (hL0 : 0 < L) (hL : L ≤ 32) (hxw : x.toNat + L ≤ 2 ^ 64)
    (hxm : Mapped m0.dmem x L)
    (hxo : x.toNat + L ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ x.toNat)
    (hsrc : src.eval (A.envAt k g st.data) = x)
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 L)
    (hQ : ∀ d2 : MachineData, CutBase S (blk a) (8 * be a) m0 d2 →
      (∀ i < 8 * be a, d2.dmem.get? (blk a + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (blk a + BitVec.ofNat 64 i)) →
      (∀ i < 32, d2.dmem.get? (fBase fsz m0 + BitVec.ofNat 64 (bo + i)) =
        if i < L then st1.data.dmem.get? (x + BitVec.ofNat 64 i) else some 0) →
      Q (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun s => ∃ g', At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a))
        B Q g' s) st1 := by
  let E := A.envAt k g st.data
  have := hF.ok
  obtain ⟨hbo8, hbo32⟩ := hbo
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo'⟩ := pre_parts h
  have hnwb := blk_nw h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  rw [offStack_iff hS0] at hbo'
  have hE4 : E.base 4 = fBase fsz m0 := by
    show (((A.regions g)[4]?).map (·.1)).getD 0 = _
    rw [h4]
    rfl
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hb1 : CutBase S (blk a) (8 * be a) m0 st1.data :=
    base_step hb rfl rfl hA.wf hm (writes_of_callOk2 hok) hlim
  have hrsp1 : rspOf st1.data = fBase fsz m0 := by
    rw [rspOf, hm.regs .rsp (.ptr 4 0) hrsp]
    show E.base 4 + BitVec.ofInt 64 0 = _
    rw [hE4]
    exact BitVec.add_zero _
  have hrdi1 : NativeRustcX64.reg st1.data .rdi = fBase fsz m0 + BitVec.ofNat 64 bo := by
    rw [NativeRustcX64.reg, hm.regs .rdi (.ptr 4 bo) hrdi]
    show E.base 4 + BitVec.ofInt 64 bo = _
    rw [hE4]
    rfl
  have hrsi1 : NativeRustcX64.reg st1.data .rsi = x := by
    rw [NativeRustcX64.reg, hm.regs .rsi src hrsi]
    exact hsrc
  have hnl : L < 2 ^ 64 := by omega
  have hrdx1 : (NativeRustcX64.reg st1.data .rdx).toNat = L := by
    rw [NativeRustcX64.reg, hm.regs .rdx len hrdx]
    show (len.eval E).toNat = _
    rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
  have hdt : (fBase fsz m0 + BitVec.ofNat 64 bo).toNat = (fBase fsz m0).toNat + bo :=
    toNat_add_ofNat _ _ (by omega)
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
    refine ⟨?_, stackOk_call h hS hrsp1 hk1 (by omega), hb1.1⟩
    have hs0 := stackOk_call h hS hrsp1 hk1 (n := 0) (by omega)
    simp only [MemcpyPre, hrdi1, hrsi1, hrdx1, hrsp1]
    refine ⟨hs0, fun i hi => hk1 _ ?_, fun i hi => hk1 _ (hxm i hi), ?_, ?_, ?_, ?_⟩
    · rw [addr_add]
      exact stack_mapped h (b := fBase fsz m0) (n := fsz) (by omega) (by omega) _ (by omega)
    · unfold NoWrap; omega
    · unfold NoWrap; omega
    · unfold Apart; omega
    · unfold Apart; omega
  refine Eventually.mono (hA.call (B := B) hm hpc hmc hPc hBi (σ := σ) (res := []) (resM := [])
    (p := p) (lim := lim) (clim := [(4, bo, bo + 32)]) (cp := [])
    (Rc := fun x => scratch st1.data Sm x) hok fun st2 hq => ?_) fun s hs => ⟨_, hs⟩
  obtain ⟨⟨⟨d, ⟨-, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩ := hq
  dsimp only at hby hsa
  rw [hrdi1, hrsi1, hrdx1] at hby
  rw [hrdi1, hrdx1] at hsa
  have hout : ∀ x, scratch st1.data Sm x → Out fsz S m0 x := fun x hx =>
    scratch_out h hS hrsp1 (by omega) hx
  have hbuf : ∀ y, InRange (fBase fsz m0 + BitVec.ofNat 64 bo) L y →
      (fBase fsz m0).toNat + bo ≤ y.toNat ∧ y.toNat < (fBase fsz m0).toNat + bo + L :=
    fun y hy => by rw [inRange_iff (by omega), hdt] at hy; omega
  have hb2 : CutBase S (blk a) (8 * be a) m0 st2.data := ⟨hdf2, (hb1.2.trans (hsa.trans hsd)).mono
    fun y hy => hy.elim id fun hy => hy.elim (fun hy => .inr (by
      have := hbuf y hy
      rw [scratch_iff hS0]
      omega)) fun hy => .inr (scratch_call h hS hrsp1 (by omega) hy)⟩
  have hnscr : ∀ y, y.toNat < (fBase fsz m0).toNat + fsz → (fBase fsz m0).toNat ≤ y.toNat →
      ¬scratch st1.data Sm y := fun y h1 h2 hy => by
    rw [scratch_iff (by rw [hrsp1]; omega), hrsp1] at hy
    omega
  have hblk2 : ∀ i < 8 * be a, st2.data.dmem.get? (blk a + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (blk a + BitVec.ofNat 64 i) := fun i hi => by
    have hx : (blk a + BitVec.ofNat 64 i).toNat = (blk a).toNat + i := toNat_add_ofNat _ _ (by omega)
    refine (hsa.trans hsd) _ fun hc => hc.elim (fun hc => ?_) fun hc => ?_
    · have := hbuf _ hc
      omega
    · have := hout _ hc
      rw [out_iff hS0 hS] at this
      omega
  obtain ⟨hfr, hal, hbd⟩ := hB st2.data hb2 (hk1.trans hkept)
  refine ⟨⟨(hsa.trans hsd).mono fun y hy => hy.elim (fun hy => .inl ?_) fun hy => .inr (.inl hy),
      fun y hy => .inl (.inl (hout y hy)),
      fun r b n hr i hi hy => hnout r b n hr i hi (hout _ hy), hkept, fun r hr => hsv.1 r hr⟩,
    (fun c hc => by cases hc), hfr, hal, hbd,
    (fun y hy => hy.elim (fun hy => (hcov st2.data y hy).elim .inl fun hy => .inr (.inl hy))
      (fun hy => .inr (.inl hy))),
    hQ st2.data hb2 hblk2 fun i hi => ?_⟩
  · have := hbuf y hy
    exact ⟨(4, bo, bo + 32), List.mem_singleton_self _, fBase fsz m0, fsz, by
      show (A.regions g)[4]? = _; exact h4, by dsimp only; omega, by dsimp only; omega⟩
  · have hb2i : (fBase fsz m0 + BitVec.ofNat 64 (bo + i)).toNat = (fBase fsz m0).toNat + bo + i := by
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have hd2 : st2.data.dmem.get? (fBase fsz m0 + BitVec.ofNat 64 (bo + i)) =
        d.get? (fBase fsz m0 + BitVec.ofNat 64 (bo + i)) :=
      hsd _ (hnscr _ (by omega) (by omega))
    rw [hd2]
    split
    · rename_i hiL
      rw [show fBase fsz m0 + BitVec.ofNat 64 (bo + i) =
          fBase fsz m0 + BitVec.ofNat 64 bo + BitVec.ofNat 64 i by rw [addr_add],
        hby i (by simp [NativeRustcX64.bytesOf]; omega)]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hk1 _ (hxm i hiL))
      rw [hv]
      rfl
    · rename_i hiL
      rw [hsa (fBase fsz m0 + BitVec.ofNat 64 (bo + i)) fun hc => by have := hbuf _ hc; omega]
      have hz := hm.bytesAt_write (b := fBase fsz m0) (sz := fsz) h4 (o := bo + 8 * (i / 8)) (n := 8)
        (by omega) (hzw (i / 8) (by omega)) (i % 8) (by simp; omega)
      rw [addr_add, show bo + 8 * (i / 8) + i % 8 = bo + i by omega] at hz
      rw [hz]
      simp [Sym.eval, byteOf]

/-- The destination of a `memcpy` into the block lies in it. -/
theorem inRange_dst (h : pre S a m0) {o L : Nat} (hL0 : 0 < L) (hoL : o + L ≤ 8 * be a)
    {x : BitVec 64} (hx : InRange (blk a + BitVec.ofNat 64 o) L x) : InRange (blk a) (8 * be a) x := by
  have hnwb := blk_nw h
  have hst : (blk a + BitVec.ofNat 64 o).toNat = (blk a).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), hst] at hx
  rw [inRange_iff hnwb]
  omega

/-- **A leaf's call of `memcpy` from the frame's buffer** at offset `bo` into the block, to a cut `B`,
from a cut whose regions are neither outer memory's stack part nor the destination: `memcpy` copies
`L ≤ 32` bytes of the buffer to the block at `o`. `B`'s new regions, aliases and bounds given its
base; its facts given the block after the call. -/
theorem memcpy_to_blk {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + fsz + 80 ≤ S)
    (h : pre S a m0) (hS : smin ≤ S) {bo : Nat} (hbo : 8 ≤ bo ∧ bo + 32 ≤ fsz) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a)) A P g st)
    (hb : CutBase S (blk a) (8 * be a) m0 st.data)
    (h4 : (A.regions g)[4]? = some (fBase fsz m0, fsz))
    {o L : Nat}
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬Out fsz S m0 (b + BitVec.ofNat 64 i) ∧
        ¬InRange (blk a + BitVec.ofNat 64 o) L (b + BitVec.ofNat 64 i))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i0 : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i0)) (hBi : B.i = i0)
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B p Sy lim [] [] = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange (blk a) (8 * be a) x ∨ scratch m0 S x)
    (hcov : ∀ d2 : MachineData, ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) x →
      InLim (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) B.dirty x)
    (hB : ∀ d2 : MachineData, CutBase S (blk a) (8 * be a) m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutBlk fsz S (blk a) (8 * be a) m0) B (gC σ [] [] (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2))
    {dst len : Sym} (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some dst)
    (hrsi : Sy.reg .rsi = some (.ptr 4 bo)) (hrdx : Sy.reg .rdx = some len)
    (hL0 : 0 < L) (hL : L ≤ 32) (hoL : o + L ≤ 8 * be a)
    (hdst : dst.eval (A.envAt k g st.data) = blk a + BitVec.ofNat 64 o)
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 L)
    (hQ : ∀ d2 : MachineData, CutBase S (blk a) (8 * be a) m0 d2 →
      (∀ i < 8 * be a, d2.dmem.get? (blk a + BitVec.ofNat 64 i) =
        if o ≤ i ∧ i < o + L then st1.data.dmem.get? (fBase fsz m0 + BitVec.ofNat 64 (bo + (i - o)))
        else st1.data.dmem.get? (blk a + BitVec.ofNat 64 i)) →
      Q (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun s => ∃ g', At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a))
        B Q g' s) st1 := by
  let E := A.envAt k g st.data
  have := hF.ok
  obtain ⟨hbo8, hbo32⟩ := hbo
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, hbo'⟩ := pre_parts h
  have hnwb := blk_nw h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  rw [offStack_iff hS0] at hbo'
  have hE4 : E.base 4 = fBase fsz m0 := by
    show (((A.regions g)[4]?).map (·.1)).getD 0 = _
    rw [h4]
    rfl
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hb1 : CutBase S (blk a) (8 * be a) m0 st1.data :=
    base_step hb rfl rfl hA.wf hm (writes_of_callOk2 hok) hlim
  have hrsp1 : rspOf st1.data = fBase fsz m0 := by
    rw [rspOf, hm.regs .rsp (.ptr 4 0) hrsp]
    show E.base 4 + BitVec.ofInt 64 0 = _
    rw [hE4]
    exact BitVec.add_zero _
  have hrsi1 : NativeRustcX64.reg st1.data .rsi = fBase fsz m0 + BitVec.ofNat 64 bo := by
    rw [NativeRustcX64.reg, hm.regs .rsi (.ptr 4 bo) hrsi]
    show E.base 4 + BitVec.ofInt 64 bo = _
    rw [hE4]
    rfl
  have hrdi1 : NativeRustcX64.reg st1.data .rdi = blk a + BitVec.ofNat 64 o := by
    rw [NativeRustcX64.reg, hm.regs .rdi dst hrdi]
    exact hdst
  have hnl : L < 2 ^ 64 := by omega
  have hrdx1 : (NativeRustcX64.reg st1.data .rdx).toNat = L := by
    rw [NativeRustcX64.reg, hm.regs .rdx len hrdx]
    show (len.eval E).toNat = _
    rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
  have hst : (blk a + BitVec.ofNat 64 o).toNat = (blk a).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hdt : (fBase fsz m0 + BitVec.ofNat 64 bo).toNat = (fBase fsz m0).toNat + bo :=
    toNat_add_ofNat _ _ (by omega)
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
    refine ⟨?_, stackOk_call h hS hrsp1 hk1 (by omega), hb1.1⟩
    have hs0 := stackOk_call h hS hrsp1 hk1 (n := 0) (by omega)
    simp only [MemcpyPre, hrdi1, hrsi1, hrdx1, hrsp1]
    refine ⟨hs0, fun i hi => hk1 _ ?_, fun i hi => hk1 _ ?_, ?_, ?_, ?_, ?_⟩
    · rw [addr_add]
      exact hbm _ (by omega)
    · rw [addr_add]
      exact stack_mapped h (b := fBase fsz m0) (n := fsz) (by omega) (by omega) _ (by omega)
    · unfold NoWrap; omega
    · unfold NoWrap; omega
    · unfold Apart; omega
    · unfold Apart; omega
  refine Eventually.mono (hA.call (B := B) hm hpc hmc hPc hBi (σ := σ) (res := []) (resM := [])
    (p := p) (lim := lim) (clim := []) (cp := [])
    (Rc := fun x => scratch st1.data Sm x ∨ InRange (blk a + BitVec.ofNat 64 o) L x) hok
    fun st2 hq => ?_)
    fun s hs => ⟨_, hs⟩
  obtain ⟨⟨⟨d, ⟨-, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩ := hq
  dsimp only at hby hsa
  rw [hrdi1, hrsi1, hrdx1] at hby
  rw [hrdi1, hrdx1] at hsa
  have hout : ∀ x, scratch st1.data Sm x → Out fsz S m0 x := fun x hx =>
    scratch_out h hS hrsp1 (by omega) hx
  have hdst2 : ∀ x, InRange (blk a + BitVec.ofNat 64 o) L x → InRange (blk a) (8 * be a) x :=
    fun x hx => by
      rw [inRange_iff (by omega), hst] at hx
      rw [inRange_iff hnwb]
      omega
  have hb2 : CutBase S (blk a) (8 * be a) m0 st2.data := ⟨hdf2, (hb1.2.trans (hsa.trans hsd)).mono
    fun x hx => hx.elim id fun hx => hx.elim (fun hx => .inl (hdst2 x hx))
      fun hx => .inr (scratch_call h hS hrsp1 (by omega) hx)⟩
  have hnscr : ∀ x, (blk a).toNat ≤ x.toNat → x.toNat < (blk a).toNat + 8 * be a →
      ¬scratch st1.data Sm x := fun x h1 h2 hx => by
    have := hout _ hx
    rw [out_iff hS0 hS] at this
    omega
  obtain ⟨hfr, hal, hbd⟩ := hB st2.data hb2 (hk1.trans hkept)
  refine ⟨⟨(hsa.trans hsd).mono fun x hx => hx.elim (fun hx => .inr (.inl (.inr hx)))
        fun hx => .inr (.inl (.inl hx)),
      fun x hx => hx.elim (fun hx => .inl (.inl (hout x hx))) fun hx => .inl (.inr (hdst2 x hx)),
      fun r b n hr i hi hx => hx.elim (fun hx => (hnout r b n hr i hi).1 (hout _ hx))
        fun hx => (hnout r b n hr i hi).2 hx,
      hkept, fun r hr => hsv.1 r hr⟩,
    (fun c hc => by cases hc), hfr, hal, hbd,
    (fun x hx => hx.elim (fun hx => .inl (hcov st2.data x hx)) (fun hx => .inr (.inl hx))),
    hQ st2.data hb2 fun i hi => ?_⟩
  have hx : (blk a + BitVec.ofNat 64 i).toNat = (blk a).toNat + i := toNat_add_ofNat _ _ (by omega)
  rw [hsd _ (hnscr _ (by omega) (by omega))]
  split
  · rename_i hi8
    rw [show blk a + BitVec.ofNat 64 i = blk a + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) by
      rw [addr_add, show o + (i - o) = i by omega],
      hby (i - o) (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      (hk1 _ (stack_mapped h (b := fBase fsz m0) (n := fsz) (by omega) (by omega) (bo + (i - o))
        (by omega)))
    rw [addr_add, hv]
    rfl
  · rename_i hi8
    exact (hsa (blk a + BitVec.ofNat 64 i) fun hc => by
      rw [inRange_iff (by omega), hst, hx] at hc
      omega)

end

end

end ProverAsm.Commit.X64.RunLayers
