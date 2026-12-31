module

public import NativeRustcVmArm.Sumcheck.Leaf.Dimensions

/-! Absorb one rate lane: an optional unaligned read, then an XOR into the frame. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeVm.Model LeanVM.Semantics Native.Keccak.Proof

@[expose] public section

/-- The byte offset `o` is past the leaf. -/
def skipOffset (o : Sym) : SBool :=
  (SBool.cmp .ult .W64 (.reg .X25) o).or (SBool.cmp .eq .W64 (.reg .X25) o)

/-- The symbolic address of the read's base is `bias` bytes from its word. -/
def biasedReader (addr : Sym) (bias : Int) : SState :=
  init [(8, false)] .sp (aliases := [(addr, (0, bias))])

/-- A block that reads a word of the leaf and writes a lane of the frame. -/
def laneReader (addr : Sym) (bias : Int) : SState :=
  init [(336, true), (8, false)] (.ptr 0 0) (aliases := [(addr, (1, bias))])

def laneValue (j : Nat) (x : Sym) : Sym := .bin .eor .W64 (.load 0 (40 + 8 * j) 8) x

/-- State after XORing the first `j` lanes of this block. -/
def lanePrefix (A : KeccakState) (w : Nat → UInt64) (base j : Nat) (i : Nat) : UInt64 :=
  if i < j then Keccak.lane A i ^^^ w (base + i) else Keccak.lane A i

end

public section

variable {m d d' : MachineData}

/-- The full rate prefix is the state that the permutation consumes. -/
theorem prefixRate (A : KeccakState) (w : Nat → UInt64) (base : Nat) :
    (Vector.ofFn fun i : Fin 25 ↦ lanePrefix A w base 17 i) = xorRate A (fun i ↦ w (base + i)) := rfl

/-- XOR one more lane in the prefix. -/
theorem prefixStep (A : KeccakState) (w : Nat → UInt64) (base j : Nat) :
    (fun i ↦ if i = j then lanePrefix A w base j j ^^^ w (base + j) else lanePrefix A w base j i) =
      lanePrefix A w base (j + 1) := by
  funext i
  by_cases h : i = j
  · subst i; simp [lanePrefix]
  · have hh : i < j + 1 ↔ i < j := by omega
    simp only [lanePrefix, h, hh, ↓reduceIte]

/-- Knowledge of a register survives a block that keeps its atom. -/
theorem regKeep [Labels] {S T : SState} {e : Env} (h : Match e S d) (h' : Match e T d')
    {rs : List XReg} (hs : Keep S rs) (ht : Keep T rs) :
    ∀ x ∈ rs, d'.regs.getXReg x = d.regs.getXReg x :=
  fun x hx ↦ Match.reg_eq h h' (hs x hx) (ht x hx)

/-- The byte offset is tested only for words inside the leaf. -/
theorem skipOffset_eval [Labels] {e : Env} {s : Sym} {o n : Nat} (ho : o < 2 ^ 64)
    (hn : n < 2 ^ 64) (hs : s.eval e = BitVec.ofNat 64 o)
    (h25 : e.regs .X25 = BitVec.ofNat 64 n) : (skipOffset s).eval e = decide (n ≤ o) := by
  change (CmpOp.apply .ult .W64 (e.regs .X25) (s.eval e) ||
    CmpOp.apply .eq .W64 (e.regs .X25) (s.eval e)) = _
  rw [hs, h25]
  simp only [CmpOp.apply, low_W64, NativeRustcVmArm.Sumcheck.RowsLeaf.ofNat_ult hn ho,
    NativeRustcVmArm.Sumcheck.RowsLeaf.ofNat_beq hn ho]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_iff]
  omega

/-- The frame's bytes before its lanes are untouched by a single lane write. -/
theorem laneStoreAs [Labels] (h : StackOk m keccak256WordsLeafStack) (hb : Body m d)
    {extra : List (BitVec 64 × Nat)} {S : SState} (hf : (frameEnv m d 336 extra).WF)
    (hm : Match (frameEnv m d 336 extra) S d') (hok : MidOk slots S = true)
    {j : Nat} (hj : j < 17) {payload : Sym} {val : UInt64}
    (hW : ∀ w ∈ S.mem, w.r = 0 ∧ 40 + 8 * j ≤ w.off ∧ w.off + w.n ≤ 40 + 8 * j + 8)
    (hw : ∀ t < 8, findWrite 0 (40 + 8 * j + t) S.mem = some (payload, t))
    (hv : payload.eval (frameEnv m d 336 extra) = val.toBitVec)
    {f : Nat → UInt64} (hL : LanesAt d.dmem m f) :
    Body m d' ∧ LanesAt d'.dmem m (fun i ↦ if i = j then val else f i) ∧
      ∀ o < 40, d'.dmem.get? (off (fb m) o) = d.dmem.get? (off (fb m) o) := by
  let e := frameEnv m d 336 extra
  have hs := sameOutside_touch hf hm (r := 0)
    (show e.regions[0]? = some (fb m, 336) from rfl) (by omega) hW
  have hfnw : (fb m).toNat + 336 ≤ 2 ^ 64 := frame_nw h
  have hs' : NativeRustcVm.SameOutside d.dmem d'.dmem
      (NativeRustcVm.InRange (off (lb m) (8 * j)) 8) := by
    intro p hp
    refine hs p ?_
    rintro (⟨o, ho, ⟨hl, hh⟩, rfl⟩ | he)
    · apply hp
      rw [off_off, inRange_off_iff (by omega) (by omega)]
      omega
    · exact he
  have hL' := wordAt_write hm (r := 0) (o := 40 + 8 * j)
    (show e.regions[0]? = some (fb m, 336) from rfl) (by omega) hw
  rw [hv, UInt64.ofBitVec_toBitVec, ← off_off] at hL'
  exact ⟨hb.frameStep h hf hm hok fun w hw ↦ ⟨(hW w hw).1, by have := (hW w hw).2.2; omega⟩,
    LanesAt.set hL (by omega) hs' hL', fun o ho ↦ hs' _ fun hR ↦ by
      rw [off_off, inRange_off_iff (by omega) (by omega)] at hR
      omega⟩

/-- The lane's old word, loaded from its slot. -/
theorem laneLoad [Labels] {j : Nat} (hj : j < 25) {extra : List (BitVec 64 × Nat)}
    {f : Nat → UInt64} (hL : LanesAt d.dmem m f) :
    (Sym.load 0 (40 + 8 * j) 8).eval (frameEnv m d 336 extra) = (f j).toBitVec := by
  apply load_ofMachine (m := d) (rs := (fb m, 336) :: extra) rfl
  rw [← off_off]
  exact hL j hj

/-- The XOR of the lane's old word and the supplied word. -/
theorem laneValue_eval [Labels] {j : Nat} (hj : j < 25) {extra : List (BitVec 64 × Nat)}
    {x : Sym} {v : UInt64} (hx : x.eval (frameEnv m d 336 extra) = v.toBitVec) {f : Nat → UInt64}
    (hL : LanesAt d.dmem m f) :
    (laneValue j x).eval (frameEnv m d 336 extra) = (f j ^^^ v).toBitVec := by
  change BinOp.apply .eor .W64 ((Sym.load 0 (40 + 8 * j) 8).eval _) _ = _
  rw [laneLoad hj hL, hx]
  exact UInt64.toBitVec_ofBitVec _ ▸ congrArg UInt64.toBitVec (word_bitvec (f j) v)

/-- XOR a word into one lane, preserving all other lanes and the frame's spills. -/
theorem laneStore [Labels] (h : StackOk m keccak256WordsLeafStack) (hb : Body m d)
    {extra : List (BitVec 64 × Nat)} {S : SState} (hf : (frameEnv m d 336 extra).WF)
    (hm : Match (frameEnv m d 336 extra) S d') (hok : MidOk slots S = true)
    {j : Nat} (hj : j < 17) {x : Sym} {v : UInt64} (hx : x.eval (frameEnv m d 336 extra) = v.toBitVec)
    (hW : ∀ w ∈ S.mem, w.r = 0 ∧ 40 + 8 * j ≤ w.off ∧ w.off + w.n ≤ 40 + 8 * j + 8)
    (hw : ∀ t < 8, findWrite 0 (40 + 8 * j + t) S.mem = some (laneValue j x, t))
    {f : Nat → UInt64} (hL : LanesAt d.dmem m f) :
    Body m d' ∧ LanesAt d'.dmem m (fun i ↦ if i = j then f j ^^^ v else f i) ∧
      ∀ o < 40, d'.dmem.get? (off (fb m) o) = d.dmem.get? (off (fb m) o) :=
  laneStoreAs h hb hf hm hok hj hW hw (laneValue_eval (by omega) hx hL) hL

variable [Host]

/-- A block that reads word `i` of the leaf and XORs it into lane `j`. -/
theorem readStore (h : StackOk m keccak256WordsLeafStack) {a : NativeRustcVm.Region} {r : RowsW}
    {P : BitVec 64} (g : Input m a r P) {st : MachineState} (hb : Body m st.data)
    {i : Nat} (hi : i < width r) {j : Nat} (hj : j < 17)
    {b : List Directive} {p : Nat} {S : SState} {x : Exit} {addr : Sym} {bias : Int}
    (hbCode : b.IsInfixAt Host.prog p) (hpc : st.pc = Host.addrOf p)
    (hrun : exec b (laneReader addr bias) = some (S, x)) (hok : MidOk slots S = true)
    (hW : ∀ w ∈ S.mem, w.r = 0 ∧ 40 + 8 * j ≤ w.off ∧ w.off + w.n ≤ 40 + 8 * j + 8)
    (hw : ∀ t < 8, findWrite 0 (40 + 8 * j + t) S.mem = some (laneValue j (le8 1 0), t))
    (haddr : addr.eval (frameEnv m st.data 336 [(off P (rowStart r (k m) + 8 * i), 8)]) =
      off P (rowStart r (k m) + 8 * i) + BitVec.ofInt 64 bias)
    {f : Nat → UInt64} (hL : LanesAt st.data.dmem m f) {R : MachineState → Prop}
    (cont : ∀ st', PcOk (frameEnv m st.data 336 [(off P (rowStart r (k m) + 8 * i), 8)])
        x (Host.addrOf (p + b.length)) st' → Body m st'.data →
      LanesAt st'.data.dmem m (fun n ↦ if n = j then f j ^^^ word r (k m) i else f n) →
      (∀ o < 40, st'.data.dmem.get? (off (fb m) o) = st.data.dmem.get? (off (fb m) o)) →
      (∀ y v, S.reg y = some v → (st'.data.regs.getXReg y).toBitVec =
        v.eval (frameEnv m st.data 336 [(off P (rowStart r (k m) + 8 * i), 8)])) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let wa := off P (rowStart r (k m) + 8 * i)
  let e := frameEnv m st.data 336 [(wa, 8)]
  obtain ⟨hn, hmap, hword, hap⟩ := g.rowWord h hb hi
  have hf : e.WF := Env.wf_of ⟨⟨frame_map h hb.frame.kept, frame_nw h⟩, ⟨hmap, hn⟩, trivial⟩
    (List.pairwise_pair.mpr (Apart.symm' (apart_frame hap h.2.1 (by decide))))
  have hm : Match e (laneReader addr bias) st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_al h, rfl, nofun, trivial⟩
      (hb.frame.sp.trans (eval_ptr00 (F := 336) _ rfl).symm) trivial trivial trivial ⟨haddr, trivial⟩
  refine exec_at hbCode hrun hf hpc hm fun st' hm' hpc' ↦ ?_
  have hx : (le8 1 0).eval e = (word r (k m) i).toBitVec := by
    apply le8_ofMachine (m := st.data) (rs := [(fb m, 336), (wa, 8)]) rfl
    rw [off_zero]
    exact hword
  obtain ⟨hb', hL', hlow⟩ := laneStore h hb hf hm' hok hj hx hW hw hL
  exact cont st' hpc' hb' hL' hlow hm'.regs

/-- The unaligned load reads one word of the selected leaf into a register. -/
theorem readLane (h : StackOk m keccak256WordsLeafStack) {a : NativeRustcVm.Region} {r : RowsW}
    {P : BitVec 64} (g : Input m a r P) {st : MachineState} (hb : Body m st.data)
    {i : Nat} (hi : i < width r)
    {b : List Directive} {p : Nat} {s : SState} {x : Exit} {addr : Sym} {reg : XReg} {bias : Int}
    (hbCode : b.IsInfixAt Host.prog p) (hpc : st.pc = Host.addrOf p)
    (hrun : exec b (biasedReader addr bias) = some (s, x)) (hmem : s.mem = [])
    (hkeep : keeps (biasedReader addr bias) s = true) (hr : s.reg reg = some (le8 0 0))
    (haddr : addr.eval (Env.ofMachine st.data [(off P (rowStart r (k m) + 8 * i), 8)]) =
      off P (rowStart r (k m) + 8 * i) + BitVec.ofInt 64 bias)
    {R : MachineState → Prop}
    (cont : ∀ st', PcOk (Env.ofMachine st.data [(off P (rowStart r (k m) + 8 * i), 8)])
        x (Host.addrOf (p + b.length)) st' → Body m st'.data → st'.data.dmem = st.data.dmem →
      (st'.data.regs.getXReg reg).toBitVec = (word r (k m) i).toBitVec →
      (∀ r, s.reg r = some (.reg r) → st'.data.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let b' := off P (rowStart r (k m) + 8 * i)
  let e := Env.ofMachine st.data [(b', 8)]
  obtain ⟨hn, hw, hword, -⟩ := g.rowWord h hb hi
  have hf : e.WF := Env.wf_of ⟨⟨hw, hn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match e (biasedReader addr bias) st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial ⟨haddr, trivial⟩
  refine exec_at hbCode hrun hf hpc hm fun st' hm' hpc' ↦ ?_
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hf hmem
  have hs := Match.saved hm hm' hf rfl hkeep
  have hso : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (fun _ ↦ False) := by
    intro p _; rw [hd]
  have hb' : Body m st'.data :=
    ⟨hb.frame.call_slots hs hso (fun _ _ _ _ hf ↦ hf.elim), fun p hp ↦ by rw [hd]; exact hb.same p hp⟩
  refine cont st' hpc' hb' hd ((hm'.regs reg _ hr).trans ?_) fun r hr' ↦ ?_
  · apply le8_ofMachine (m := st.data) (rs := [(b', 8)]) rfl
    rw [off_zero]
    exact hword
  · have he : (biasedReader addr bias).reg r = some (.reg r) := by
      unfold biasedReader init SState.reg
      rw [allXRegs_map_getElem?]
      rfl
    exact Match.reg_eq hm hm' he hr'

end
end NativeRustcVmArm.Sumcheck.Leaf
