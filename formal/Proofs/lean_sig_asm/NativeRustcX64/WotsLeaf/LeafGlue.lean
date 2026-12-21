module

public import NativeRustcX64.WotsLeaf.LeafBasic
public import NativeRustcX64.WotsLeaf.ChainSpec
public import NativeRustcX64.WotsLeaf.Bytes
public import NativeRustcX64.WotsLeaf.Load
public import NativeRustcX64.WotsLeaf.Blk
public import NativeRustc.Sphincs.EncodeFacts

/-!
# The leaf's glue (x86-64)

`leaf_block`: a block of the leaf run from a state of the frame. `Run.LeafKeep`: the frame's
bytes the leaf reads after the chains (the digits, the output's and `PK.seed`'s addresses, the
key's address words), kept by every block and call that writes at `816` or above
(`LeafKeep.of_block`, `LeafKeep.of_call`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym

public section

theorem addr_add' (b : BitVec 64) (o i : Nat) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem bytesAt_append_left' {d : DataMem} {a : BitVec 64} {p q : List UInt8}
    (h : BytesAt d a (p ++ q)) : BytesAt d a p := fun i hi ↦ by
  rw [h i (by simp; omega), List.getElem_append_left hi]

theorem bytesAt_append_right' {d : DataMem} {a : BitVec 64} {p q : List UInt8}
    (h : BytesAt d a (p ++ q)) : BytesAt d (a + BitVec.ofNat 64 p.length) q := fun i hi ↦ by
  rw [addr_add', h (p.length + i) (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem bytesAt_append' {d : DataMem} {a : BitVec 64} {p q : List UInt8}
    (hp : BytesAt d a p) (hq : BytesAt d (a + BitVec.ofNat 64 p.length) q) :
    BytesAt d a (p ++ q) := fun i hi ↦ by
  by_cases h : i < p.length
  · rw [hp i h, List.getElem_append_left h]
  · have := hq (i - p.length) (by simp at hi; omega)
    rw [addr_add', show p.length + (i - p.length) = i by omega] at this
    rw [this, List.getElem_append_right (by omega)]

theorem bytesOf_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (h : BytesAt d a bs) (hn : bs.length = n) : bytesOf d a n = bs := by
  subst hn
  exact Hasher.bytesOf_of_bytesAt h

section
variable [Kraken.Labels]

/-- **A narrow store of a zero-extended load** from the frame, written to the frame. -/
theorem frame_write_tz {r : Run} {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (h0 : env.regions[0]? = some (r.base, frameRegion)) {o o' n : Nat} (ho : o + n ≤ frameRegion)
    {w : Width} (hwn : w.bytes = n) (hw32 : w.bits ≤ 32)
    (hw : covers S.mem 0 o n (.un .trunc w (.un (.zext w) .W32 (.load 0 o' n))) = true)
    {bs : List UInt8} (hlen : bs.length = n) (hn : n ≤ 8) (h : BytesAt env.mem0 (r.off o') bs) :
    BytesAt m'.dmem (r.off o) bs := by
  have hb : env.base 0 = r.base := by simp [Sym.Env.base, h0]
  exact bytesAt_write_tz hm h0 ho hwn hw32 hw hlen hn (by rw [hb]; exact h)

omit [Kraken.Labels] in
/-- Two adjacent byte ranges of the frame. -/
theorem bytesAt_cat' {r : Run} {d : DataMem} {o n : Nat} {p q : List UInt8} (hn : p.length = n)
    (hp : BytesAt d (r.off o) p) (hq : BytesAt d (r.off (o + n)) q) :
    BytesAt d (r.off o) (p ++ q) :=
  bytesAt_append' hp (by rw [hn, Run.off_add]; exact hq)

/-- A frame pointer's value. -/
theorem eval_ptr' {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (o : Nat) : (Sym.ptr 0 (o : Int)).eval (r.env m vars ret) = r.off o := by
  show r.base + BitVec.ofInt 64 (o : Int) = r.base + BitVec.ofNat 64 o
  simp

theorem regs0' {r : Run} (m : MachineData) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (r.env m vars ret).regions[0]? = some (r.base, frameRegion) := rfl

/-- **A write of `n` bytes** whose value evaluates to `w`. -/
theorem write_eval' {r : Run} {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (r.env m vars ret) S m') {o n : Nat} {v : Sym} {w : BitVec 64}
    (hle : o + n ≤ frameRegion)
    (hw : ∀ i < n, findWrite 0 (o + i) S.mem = some (v, i)) (hv : v.eval (r.env m vars ret) = w)
    {bs : List UInt8} (hbs : (List.range n).map (byteOf w) = bs) : BytesAt m'.dmem (r.off o) bs :=
  hbs ▸ hv ▸ hm.bytesAt_write (regs0' m vars ret) hle hw

/-- The bytes of a load of known bytes. -/
theorem bytes_load' {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {o n : Nat} {bs : List UInt8} (h : BytesAt m.dmem (r.off o) bs) (hl : bs.length = n)
    (hn : n ≤ 8) : (List.range n).map (byteOf ((r.env m vars ret).load 0 o n)) = bs := by
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, byteOf_load h2 hn]
  show (m.dmem.get? (r.base + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [show r.base + BitVec.ofNat 64 (o + t) = r.off o + BitVec.ofNat 64 t by
    rw [Run.off_add]; rfl, h t h2]
  rfl

/-- A load of a word's bytes is the word. -/
theorem load_word' {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {o : Nat} {v : UInt64} (h : r.WordAt m o v) : (r.env m vars ret).load 0 o 8 = v.toBitVec := by
  rw [Env.load_of_bytesAt (bs := wordBytes v) (length_wordBytes v)
    (by show BytesAt m.dmem (r.base + BitVec.ofNat 64 o) _; exact h)]
  exact ofInt_ofBytes_wordBytes' v

omit [Kraken.Labels] in
theorem regIs_toNat' {m : MachineData} {x : Reg64} {n : Nat} (h : reg m x = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) : (reg m x).toNat = n := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

omit [Kraken.Labels] in
theorem regIs_of_saved' {x : Reg64} (hx : calleeSaved x = true) {m m' : MachineData}
    {v : BitVec 64} (h : Run.RegIs m x v) (hS : Saved m m') : Run.RegIs m' x v := by
  unfold Run.RegIs reg; rw [hS.1 x hx]; exact h

/-- A frame address as `ofNat`. -/
theorem ptr_eval' {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (o : Nat) : (Sym.ptr 0 (o : Int)).eval (r.env m vars ret) = r.off o := eval_ptr' o

end

section
variable [Host]

/-- **A block of the leaf's stretch**, run from a state of the frame. -/
theorem leaf_block (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre)
    {b : List Directive} {j : Nat} (hb : b.IsInfixAt Sphincs.WotsLeaf.code j) (hne : b ≠ [])
    {known : List (Reg64 × Sym)} {S : SState} {x : Exit}
    (hx : exec b (Run.frameState known) = some (S, x)) {m : MachineData} (hF : r.Frame m)
    (hknown : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval
      (r.env m (fun _ ↦ 0) (Host.addrOf (r.k + j + b.length)).toBitVec)) known)
    {R : MachineState → Prop}
    (cont : ∀ st, (r.env m (fun _ ↦ 0) (Host.addrOf (r.k + j + b.length)).toBitVec).WF →
      Match (r.env m (fun _ ↦ 0) (Host.addrOf (r.k + j + b.length)).toBitVec) S st.data →
      PcOk (r.env m (fun _ ↦ 0) (Host.addrOf (r.k + j + b.length)).toBitVec) x
        (Host.addrOf (r.k + j + b.length)) st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (r.k + j)⟩ := by
  have hk := hb.trans hp.1 hne
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (Host.addrOf (r.k + j + b.length)).toBitVec
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (r.k + j + b.length)).toBitVec)
    (known := known) (labels := []) (bounds := []) (aliases := []) hknown trivial trivial trivial
  exact Sym.exec_then hk hx hwf (fun _ _ ↦ rfl) hm fun st hm' hpc ↦ cont st hwf hm' hpc

/-- The pc after a block that ends at the directive `j'`. -/
theorem pc_after' {k j j' : Nat} {ds : List Directive} (h : j + ds.length = j') :
    Host.addrOf (k + j + ds.length) = Host.addrOf (k + j') := by
  rw [Nat.add_assoc, h]

/-- **A label of the function** is the address of the block it starts. -/
theorem labelAt' {k : Nat} (hp : Placed Sphincs.WotsLeaf.code k) {b : List Directive} {j : Nat}
    (hb : b.IsInfixAt Sphincs.WotsLeaf.code j) {l : Label} {b' : List Directive}
    (h : b = .label l :: b') : Kraken.Labels.label! l = Host.addrOf (k + j) := by
  subst h
  exact hp.label (List.IsInfixAt.cons hb).1

theorem goto' {R : MachineState → Prop} {st : MachineState} {p : Int64} (hpc : st.pc = p)
    (h : Eventually (step1 Host.exe) R ⟨st.data, p⟩) : Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact h

end

end

end NativeRustcX64.WotsLeafProof
