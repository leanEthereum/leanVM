module

public import ProverAsm.Commit.X64.RunLayers.Driver.Prologue
public import ProverAsm.Commit.X64.RunLayers.Driver.Model
public import ProverAsm.Commit.X64.RunLayers.Sweep
public import ProverAsm.Commit.X64.RunLayers.Oct.Calls
public import ProverAsm.Commit.X64.StandardBase
public import ProverAsm.Commit.X64.Twiddle
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Contract.Commit.Equiv

/-!
# `run_layers`' driver: the model's buffer and the return

The model's call (`target`): `runLayersSub` of the buffer and the source as the model's buffers
(`bufM`, `srcM`). `target_done`: a buffer that holds `target` on its rows holds `RunLayersPost`'s rows
(`Done`); `post_of` the rest of `RunLayersPost` from the facts every cut carries, `ret_fin` a return
leaf. `Inv44`: at the layers' head, the model's call is the model's loop from the head's layer on the
buffer's rows, reading the source while ghost `21` is not zero. `c27_step`: from `c27` to the return
(no layer to run) or the head.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt ProverAsm.Contract.Commit.Equiv
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## Words -/

/-- A word of a list of `K` in memory. -/
theorem kAt_ks {d : DataMem} {p : BitVec 64} {xs : List K} (h : KsAt d p xs) {i : Nat} (hi : i < xs.length) :
    kAt d (p + BitVec.ofNat 64 (8 * i)) = xs.getD i 0 := by
  have hl : ∀ t < 8, 8 * i + t < (xs.flatMap K.toBytes).length := fun t ht => by
    rw [length_flatMap_toBytes]; omega
  rw [kAt_of_word (v := (xs.getD i 0).lane.toBitVec) (wordOf_byteOf fun t ht => ?_)]
  rw [addr_add, h.2 _ (hl t ht)]
  have e := Twiddle.getElem?_flatMap_toBytes xs i t hi ht
  rw [List.getElem?_eq_getElem (hl t ht), show (xs.getD i 0).lane = UInt64.ofBitVec (xs.getD i 0).lane.toBitVec from rfl,
    NativeRustcX64.Hasher.wordBytes_ofBitVec, List.getElem?_map, List.getElem?_range ht] at e
  exact e

/-- A mapped word's bytes are its value's. -/
theorem bytes_kAt {d : DataMem} {q : BitVec 64} (hm : Mapped d q 8) : BytesAt d q (kAt d q).toBytes := by
  have hw := LeafHash.wordOf_lt d q (n := 8) le_rfl
  have hb := Standard.bytes_of_wordOf hm (x := BitVec.ofNat 64 (wordOf d q 8))
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw])
  intro i hi
  have hi8 : i < 8 := by simpa [K.toBytes, length_wordBytes] using hi
  rw [hb i hi8]
  simp only [kAt, K.toBytes, show UInt64.ofNat (wordOf d q 8) = UInt64.ofBitVec (BitVec.ofNat 64 (wordOf d q 8)) from rfl,
    NativeRustcX64.Hasher.wordBytes_ofBitVec, List.getElem_map, List.getElem_range]

/-! ## The model's call -/

/-- The buffer's words as the model's buffer. -/
def bufM (a : RunLayersArgs) : Buf := fun i j ↦ a.buf.getD (i * a.numNtts + j) 0

/-- The source's words as the model's buffer. -/
def srcM (a : RunLayersArgs) : Option Buf := a.src.map fun s i j ↦ s.2.getD (i * a.numNtts + j) 0

/-- The live rows. -/
def liveM (a : RunLayersArgs) : Option (List Nat) := a.live.map (·.2)

/-- **The model's call.** -/
def target (a : RunLayersArgs) : Buf :=
  runLayersSub (AdditiveNtt.standard a.dim) (bufM a) (srcM a) a.N a.first a.outer a.sub (liveM a)

/-- The rows the call must leave right hold the contract's words. -/
def Done (a : RunLayersArgs) (d : DataMem) : Prop :=
  ∀ r ∈ a.rowsOut, ∀ l < a.numNtts,
    bufAt d a.bufPtr a.numNtts r l = runLayersAt a.dim a.N a.numNtts a.first a.outer a.sub (input a) r l

section
variable [Host] {k S : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- `RunLayersPre`'s live rows. -/
theorem pre_live (h : RunLayersPre S a m0) :
    match a.live with
    | none => stackArg m0 5 = 0
    | some (p, rs) => stackArg m0 5 = p.toNat ∧ p ≠ 0 ∧ stackArg m0 6 = rs.length ∧
        (∀ i (h : i < rs.length), UsizeAt m0.dmem (off p (8 * i)) rs[i]) ∧ rs.Pairwise (· ≤ ·) ∧
        (∀ r ∈ rs, r < 2 ^ (a.N - a.outer)) ∧ OffStack m0 S p (8 * rs.length) ∧
        Apart p (8 * rs.length) a.bufPtr (8 * a.buf.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, -⟩ := h
  exact h20

/-- The rows the call must leave right are the sub-block's. -/
theorem rowsOut_lt (h : RunLayersPre S a m0) : ∀ r ∈ a.rowsOut, r < 2 ^ (a.N - a.outer) := by
  intro r hr
  have hl := pre_live h
  unfold RunLayersArgs.rowsOut at hr
  cases hlv : a.live with
  | none => rw [hlv] at hr; simpa using hr
  | some q => rw [hlv] at hl hr; exact hl.2.2.2.2.2.1 r hr

/-- **The model's call holds the contract's words.** -/
theorem target_done (h : RunLayersPre S a m0) {d : DataMem}
    (hd : ∀ r < 2 ^ (a.N - a.outer), ∀ l < a.numNtts, bufAt d a.bufPtr a.numNtts r l = target a r l) :
    Done a d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, hf, -, hs⟩ := pre_main h
  have hin : ∀ i < 2 ^ (a.N - a.outer), ∀ j < a.numNtts,
      (srcM a).getD (bufM a) i j = (input a).getD (i * a.numNtts + j) 0 := fun i _ j _ => by
    unfold srcM bufM input; cases a.src <;> rfl
  intro r hr l hl
  have hrr := rowsOut_lt h r hr
  rw [hd r hrr l hl, target]
  have hl' := pre_live h
  unfold liveM
  unfold RunLayersArgs.rowsOut at hr
  cases hlv : a.live with
  | none =>
    exact runLayersSub_eq a.dim a.N a.numNtts a.first a.outer a.sub (pre_dim h).2 (pre_dim h).1 ho hf hs _ _ _ hin
      r hrr l hl
  | some q =>
    rw [hlv] at hl' hr
    exact runLayersSub_eq_live a.dim a.N a.numNtts a.first a.outer a.sub (pre_dim h).2 (pre_dim h).1 ho hf hs _ _ _
      hin q.2 hl'.2.2.2.2.2.1 r hr l hl

/-- A word of the buffer's rows is data memory at the entry. -/
theorem buf_word_mapped (h : RunLayersPre S a m0) {r l : Nat} (hr : r < 2 ^ (a.N - a.outer))
    (hl : l < a.numNtts) : Mapped m0.dmem (a.bufPtr + BitVec.ofNat 64 (8 * (r * a.numNtts + l))) 8 := by
  obtain ⟨-, -, hks, hlen, -⟩ := pre_main h
  have hrn : (r + 1) * a.numNtts ≤ 2 ^ (a.N - a.outer) * a.numNtts := Nat.mul_le_mul_right _ hr
  intro i hi
  rw [addr_add, hks.2 _ (by rw [length_flatMap_toBytes, hlen]; rw [Nat.add_mul] at hrn; omega)]
  rfl

/-- **`RunLayersPost`** from the facts every cut carries and the rows. -/
theorem post_of (h : RunLayersPre S a m0) {d : MachineData} (hb : Base S a m0 d) (hsv : Saved m0 d)
    (hD : Done a d.dmem) : RunLayersPost S a m0 d := by
  refine ⟨fun r hr l hl => ?_, hb.2, hsv⟩
  have e := hD r hr l hl
  unfold input at e
  rw [← e]
  exact bytes_kAt fun i hi => hsv.2 _ (buf_word_mapped h (rowsOut_lt h r hr) hl i hi)

/-- The machine at the call's end. -/
def Fin (S : Nat) (a : RunLayersArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ RunLayersPost S a m0 st.data) ∨ AtStop st

/-- The buffer's rows kept by a leaf that writes only the frame's first `224` bytes. -/
theorem bufAt_keep (h : RunLayersPre S a m0) (hS : 224 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232)) {d d' : DataMem}
    (hs : SameOutside d d' (InLim env [(0, 0, 224)])) {r l : Nat} (hr : r < 2 ^ (a.N - a.outer))
    (hl : l < a.numNtts) : bufAt d' a.bufPtr a.numNtts r l = bufAt d a.bufPtr a.numNtts r l := by
  obtain ⟨-, -, -, hlen, -⟩ := pre_main h
  have hrn : (r + 1) * a.numNtts ≤ 2 ^ (a.N - a.outer) * a.numNtts := Nat.mul_le_mul_right _ hr
  refine bufAt_frame hs fun i hi => ?_
  rw [addr_add]
  exact buf_not_lim0 h hS h0 (by unfold bufLen; rw [hlen]; rw [Nat.add_mul] at hrn; omega)

/-- **A return leaf** from a cut with `R8`'s regions, the rows done. -/
theorem ret_fin (h : RunLayersPre S a m0) (hS : 224 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A P g st) (hR : A.regions g = R8 m0) (hb : Base S a m0 st.data)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk 224 A.toCut Sy (.var 16) [(0, 0, 224)] = true)
    (hd : ∀ r < 2 ^ (a.N - a.outer), ∀ l < a.numNtts,
      bufAt st.data.dmem a.bufPtr a.numNtts r l = target a r l) : Fin S a m0 st' := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hok
  have hw : writesWithin Sy [(0, 0, 224)] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have h0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232) := by
    show (A.regions g)[0]? = _; rw [hR]; rfl
  have hb' := base_step hb rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
  exact .inl ⟨h1, h2, post_of h hb' h3 (target_done h fun r hr l hl =>
    (bufAt_keep h hS h0 (hm.sameOutside_within hA.wf hw) hr hl).trans (hd r hr l hl))⟩

/-! ## The layers' head -/

/-- What the next sweep reads: the source while ghost `21` is not zero, else the buffer. -/
def inBuf (a : RunLayersArgs) (g : Nat → BitVec 64) (d : DataMem) : Buf :=
  if g 21 = 0 then bufAt d a.bufPtr a.numNtts else bufAt d (g 21) a.numNtts

/-- **At the layers' head**: `layer` (ghost `20`) from `first_layer` on, below `N`; the source in ghost `21`
only at the first layer; the model's call the model's loop from `layer` on the buffer's rows. -/
def Inv44 [Kraken.Labels] (S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Base S a m0 d ∧ G8 m0 g ∧ a.first ≤ (g 20).toNat ∧ (g 20).toNat < a.N ∧
    (g 21 = 0 ∨ ((g 20).toNat = a.first ∧ ∃ xs, a.src = some (g 21, xs))) ∧
    ∃ f, a.N - (g 20).toNat ≤ f ∧ ∀ r < 2 ^ (a.N - a.outer), ∀ l < a.numNtts,
      target a r l = runLayersLoop (AdditiveNtt.standard a.dim) a.N a.outer a.sub (liveM a) f (g 20).toNat
        (inBuf a g d.dmem) (bufAt d.dmem a.bufPtr a.numNtts) r l

/-- The words the call reads are as many as the buffer's. -/
theorem input_length (h : RunLayersPre S a m0) : (input a).length = a.buf.length := by
  have hs := pre_src h
  unfold input
  revert hs
  cases a.src with
  | none => intro; rfl
  | some q => intro hq; exact hq.2.2.2.1

/-- The source's words at a cut, as at the entry. -/
theorem src_ks (h : RunLayersPre S a m0) {d : MachineData} (hb : Base S a m0 d) {p : BitVec 64} {xs : List K}
    (hsq : a.src = some (p, xs)) : KsAt d.dmem p xs := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨hbnw, -⟩ := buf_off h
  have hs := pre_src h
  rw [hsq] at hs
  obtain ⟨-, -, -, -, hksx, hxo, hxap⟩ := hs
  exact ⟨hksx.1, hksx.2.agree (by rw [length_flatMap_toBytes]; exact agree_of hS0 hbnw hb hxo hxap)⟩

/-- The model's buffers on the rows: the buffer's words and the source's. -/
theorem bufM_eq (h : RunLayersPre S a m0) {d : DataMem} {p : BitVec 64} {xs : List K} (hk : KsAt d p xs)
    (hl : xs.length = a.buf.length) {q j : Nat} (hq : q < 2 ^ (a.N - a.outer)) (hj : j < a.numNtts) :
    bufAt d p a.numNtts q j = xs.getD (q * a.numNtts + j) 0 := by
  obtain ⟨-, -, -, hlen, -⟩ := pre_main h
  have hrn : (q + 1) * a.numNtts ≤ 2 ^ (a.N - a.outer) * a.numNtts := Nat.mul_le_mul_right _ hq
  exact kAt_ks hk (by rw [hl, hlen]; rw [Nat.add_mul] at hrn; omega)

/-! ## From `c27` -/

def σ27 : List (Nat × Sym) := [(21, .var 2)]

omit [Host] in
theorem c27c : (c27.dirty ++ [(0, 0, 224)]).all (covered σ27 [] c27 c44) = true := by decide

/-- **From `c27`**: the return when no layer runs, else the layers' head. -/
theorem c27_step (hp : Placed code k) (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c27 (P27 S a m0) g st) :
    Eventually (step1 Host.exe)
      (fun st => Fin S a m0 st ∨ ∃ g, At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st) st := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hb0, hG, h20, hks⟩ := hA.p
  obtain ⟨-, -, -, hlen, -, hr9, -, -, -, -, ho, hfN, hN, -⟩ := pre_main h
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 224 := hA.fixed.base_eq
  have hR : c27.regions g = R8 m0 := R8_of rfl h17 hG
  let E := c27.envAt k g st.data
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232) := by
    show (c27.regions g)[0]? = _; rw [hR]; rfl
  have v9 : (Sym.var 9).eval E = BitVec.ofNat 64 a.N := (hA.fixed.regs .r9).trans (ofNat_of_toNat hr9)
  have hf64 : (BitVec.ofNat 64 a.first).toNat = a.first := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : CmpOp.apply .ult .W64 ((Sym.var 20).eval E) ((Sym.var 9).eval E) = decide (a.first < a.N) := by
    rw [v9, show (Sym.var 20).eval E = _ from h20, ult64, hf64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hil := input_length h
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w27 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no layer: the return
    have h1 : (!CmpOp.apply .ult .W64 ((Sym.var 20).eval E) ((Sym.var 9).eval E)) = true := hc.1
    rw [hlt] at h1
    have hfe : a.first = a.N := by simp at h1; omega
    simp only [show ¬a.first < a.N by omega, ite_false] at hks
    refine .done _ (.inl (ret_fin h hS hA hR hb0 hm hpc x27 fun r hr l hl => ?_))
    rw [bufM_eq h hks hil hr hl, target, runLayersSub, hfe, Nat.sub_self]
    show _ = (srcM a).getD (bufM a) r l
    unfold srcM bufM input
    cases a.src <;> rfl
  · -- the head
    have h1 : (!CmpOp.apply .ult .W64 ((Sym.var 20).eval E) ((Sym.var 9).eval E)) = false := hc.1
    rw [hlt] at h1
    have hfl : a.first < a.N := by simpa using h1
    simp only [hfl, ite_true] at hks
    have hw := writes_of_edgeOkF e27
    have hb := base_step hb0 rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
    have hks' := ks_keep h hS h0 rfl hks (hm.sameOutside_within hA.wf hw)
    have hR' : c44.regions (gOf σ27 E) = R8 m0 := R8_of rfl h17 hG
    have e20 : (gOf σ27 E 20).toNat = a.first := by rw [show gOf σ27 E 20 = g 20 from rfl, h20, hf64]
    have e21 : gOf σ27 E 21 = reg m0 .rcx := hA.fixed.regs .rcx
    refine .done _ (.inr ⟨_, hA.nextF (B := c44) hm hpc (k0 := 21) (σ := σ27) (p := 3) (lim := [(0, 0, 224)])
      e27 (fresh2_none (by decide)) (argAl_ok hR') (fun q hq => by cases hq)
      (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c27c hx)) fun hx => hx.elim)
      ⟨hb, hG, by rw [e20], by rw [e20]; exact hfl, ?_, a.N - a.first, by rw [e20], fun r hr l hl => ?_⟩⟩)
    · have hs := pre_src h
      revert hs
      cases hsq : a.src with
      | none => intro hq; exact .inl (e21.trans hq)
      | some q => intro hq; exact .inr ⟨e20, q.2, by rw [e21, hq.1]⟩
    · rw [target, runLayersSub, e20]
      refine runLayersLoop_congr a.dim a.N a.outer a.sub (pre_dim h).1 (liveM a) a.numNtts _ _ _ _ _ _ ho
        (fun q hq j hj => ⟨?_, (bufM_eq h hks' rfl hq hj).symm⟩) r hr l hl
      have hs := pre_src h
      unfold inBuf srcM
      revert hs
      cases hsq : a.src with
      | none =>
        intro hs0
        rw [e21, hs0]
        simp only [↓reduceIte, Option.map_none, Option.getD_none]
        exact (bufM_eq h hks' rfl hq hj).symm
      | some sq =>
        intro hs1
        rw [e21, hs1.1]
        simp only [hs1.2.1, ↓reduceIte, Option.map_some, Option.getD_some]
        exact (bufM_eq h (src_ks h hb hsq) hs1.2.2.2.1 hq hj).symm

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
