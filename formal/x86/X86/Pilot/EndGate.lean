module

public import X86.Pilot.EndGateImage
public import X86.Pilot.NonVacuity
public import X86.Cfg.EndStatement

/-!
# The end statement's precondition is satisfiable

The gate against an end statement that holds for want of a state (`X86.End.EndStatement`): in `NonVacuity`'s host of
the program (every data item at its address in the binary, libc's contracts at the traps, `codeLibc`), for any target
whose image is the program's, any guest and input of at most `2^32` bytes and any capacity up to `2^32`, a state
satisfies `X86.End.Args` with `stackBytes` of stack, with the image loaded, that input and that capacity
(`args_satisfiable`); so `X86.End.Pre` is satisfiable on every such input the specification does not answer
`Error::Prove` (`pre_satisfiable`).

The state: the image's data pieces written at their addresses (`imgW`, from `0x200CE0`, below `2^22`), the stack
window below RSP `2^40 + 8`, the guest at `2^41`, the input at `2^42`, the output buffer at `2^43`, the allocator's
registry `NonVacuity.pool`'s byte at `0x20000`; nothing below the image is data memory (`gate_low`), so the null page
is free.
-/

namespace X86.Pilot.EndGate

open X86 X86.Code X86.Alloc X86.AllocModel X86.NonVacuity X86.End

@[expose] public section

section

attribute [local instance] codeXHost pool

/-! ## The image at its addresses -/

theorem addr_base : Host.addrOf p314Offset = Int64.ofNat 2100448 :=
  (unitHost_addrOf (h := unit_lt) p314Offset).trans (Int64.sub_add_cancel _ _)

theorem base_toNat : (Host.addrOf p314Offset).toBitVec.toNat = 2100448 := by
  rw [addr_base, Int64.toBitVec_ofNat']
  rfl

/-- **An item of the image in the data pieces**: `u` bytes after their start, loaded wherever they are. -/
theorem piece_fact {l : Label} {ds : List Directive} {a : Nat} (h : Piece l ds a) :
    ∃ u, u + usizes ds ≤ usizes region ∧ Labels.label l = Host.addrOf p314Offset + .ofNat u ∧
      ∀ d, DirsAt d (Host.addrOf p314Offset) region → DirsAt d (Labels.label l) ds := by
  obtain ⟨hm, h0⟩ := h
  obtain ⟨j, t, ht⟩ := infix_of_mem hm
  have hne : ds ≠ [] := by rintro rfl; simp at h0
  have hjl : j ≤ region.length := Nat.le_of_not_lt fun hlt =>
    hne (List.append_eq_nil_iff.mp (ht.trans (List.drop_eq_nil_of_le (Nat.le_of_lt hlt)))).1
  have hsplit : region = region.take j ++ (ds ++ t) := by
    show ps314.flatten = (ps314.flatten).take j ++ (ds ++ t)
    rw [ht, List.take_append_drop]
  have hfree := region_free
  rw [hsplit, instrFree_append, instrFree_append] at hfree
  simp only [Bool.and_eq_true] at hfree
  obtain ⟨hf1, hf2, -⟩ := hfree
  have hsz := congrArg usizes hsplit
  rw [usizes_append, usizes_append] at hsz
  have htake : (region.take j).IsInfixAt Host.prog p314Offset := (List.take_prefix j region).trans region_in
  have haddr := Host.addrOf_span htake hf1
  rw [List.length_take_of_le hjl] at haddr
  have hin : ds.IsInfixAt Host.prog (p314Offset + j) := List.IsInfixAt.trans ⟨t, ht⟩ region_in hne
  have hlab := label_of_labelsAt labels_ok hin h0
  refine ⟨usizes (region.take j), by omega, hlab.trans haddr, fun d hd => ?_⟩
  rw [hsplit] at hd
  obtain ⟨-, h2⟩ := DirsAt.split hf1 hd
  rw [hlab, haddr]
  exact (DirsAt.split hf2 h2).1

/-- **An item's bytes lie in `[0x200CE0, 2^22)`.** -/
theorem piece_bounds {l : Label} {ds : List Directive} {a : Nat} (h : Piece l ds a) :
    2100448 ≤ (Labels.label l).toBitVec.toNat ∧ (Labels.label l).toBitVec.toNat + usizes ds ≤ 3197702 := by
  obtain ⟨u, hu, hl, -⟩ := piece_fact h
  have hr := region_size
  have hb := base_toNat
  rw [hl, toBitVec_add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, hb]
  simp only [regionMax] at hr
  omega

/-- The image's data pieces written at their addresses. -/
@[irreducible] noncomputable def imgW (d : DataMem) : DataMem :=
  writeBytes d (Host.addrOf p314Offset).toBitVec (dirBytes (Host.addrOf p314Offset) region)

theorem imgW_len : (dirBytes (Host.addrOf p314Offset) region).length ≤ 1097254 := by
  rw [dirBytes_length _ region_free]
  exact region_size

/-- **The image is loaded** in `imgW d`. -/
theorem imgW_loaded (d : DataMem) : Loaded image (imgW d) := by
  have hd : DirsAt (imgW d) (Host.addrOf p314Offset) region := by
    unfold imgW
    exact dirsAt_of_bytesAt region_free (writeBytes_at _ _ _ (by have := imgW_len; omega))
  exact image_pieces.imp fun _ _ _ h => by
    obtain ⟨-, -, -, hl⟩ := piece_fact h
    exact hl _ hd

/-- `imgW` keeps every byte from `2^22`. -/
theorem imgW_get (d : DataMem) {q : BitVec 64} (hq : 4194304 ≤ q.toNat) : (imgW d).get? q = d.get? q := by
  have hl := imgW_len
  unfold imgW
  refine writeBytes_out _ d _ q (by omega) ?_
  have hb := base_toNat
  unfold InRange
  bv_omega

theorem Mapped.imgW {d : DataMem} {x : BitVec 64} {n : Nat} (h : Mapped d x n) : Mapped (EndGate.imgW d) x n := by
  unfold EndGate.imgW
  exact EndGate.Mapped.writeBytes h _ _

theorem BytesAt.imgW {d : DataMem} {x : BitVec 64} {xs : List UInt8} (h : BytesAt d x xs) (hx : 4194304 ≤ x.toNat)
    (hnw : x.toNat + xs.length ≤ 2 ^ 64) : BytesAt (EndGate.imgW d) x xs := fun i hi => by
  rw [imgW_get d (by bv_omega)]
  exact h i hi

/-- **Every item is apart from a range from `2^22` or below `0x200CE0`.** -/
theorem image_apart (x : BitVec 64) (n : Nat) (h : 4194304 ≤ x.toNat ∨ x.toNat + n ≤ 2100448) :
    image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) x n :=
  image_pieces.imp fun _ _ _ hp => by
    have := piece_bounds hp
    unfold Apart
    omega

/-- **Every label of the program is below `2^32`** in the host (below `2^22`). -/
theorem labels_low (l : Label) (k : Nat) (hk : Host.prog[k]? = some (.label l)) :
    (Labels.label l).toBitVec.toNat < 2 ^ 32 := by
  rw [label_eq_addrOf (findIdx?_of_labelsAt labels_ok hk)]
  have hsb := sizeBefore_le_length ((unitLayout 0).apply prog) k
  rw [apply_length, prog_length, u581] at hsb
  rw [show Host.addrOf k = _ from unitHost_addrOf (h := unit_lt) k, u314]
  have e : (Int64.ofNat 2100448 - Int64.ofNat 44720 : Int64) = Int64.ofNat 2055728 := by decide
  rw [e, Int64.toBitVec_add, Int64.toBitVec_ofNat', Int64.toBitVec_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [Nat.reducePow]
  omega

/-! ## The state -/

/-- The bytes `2^40 + 8 - stackBytes` from which the stack window starts. -/
abbrev stkA : Nat := 1099507433480

/-- The stack window and the output buffer, zero. -/
def memA (cap : Nat) : DataMem := fill (fill ∅ (BitVec.ofNat 64 stkA) 4194312) (BitVec.ofNat 64 8796093022208) cap

/-- With the guest. -/
def memB (gb : List UInt8) (cap : Nat) : DataMem := writeBytes (memA cap) (BitVec.ofNat 64 2199023255552) gb

/-- The memory before the image: with the input. -/
def mem0 (gb input : List UInt8) (cap : Nat) : DataMem := writeBytes (memB gb cap) (BitVec.ofNat 64 4398046511104) input

/-- **The gate's state**: RSP `2^40 + 8`, the guest at `2^41`, the input at `2^42`, the output at `2^43`. -/
noncomputable def gateState (gb input : List UInt8) (cap : Nat) : MachineData where
  regs :=
    { rsp := UInt64.ofNat 1099511627784, rdi := UInt64.ofNat 2199023255552, rsi := UInt64.ofNat gb.length,
      rdx := UInt64.ofNat 4398046511104, rcx := UInt64.ofNat input.length, r8 := UInt64.ofNat 8796093022208,
      r9 := UInt64.ofNat cap }
  dmem := imgW (mem0 gb input cap)

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- No byte below the image's is data memory in the gate's state. -/
theorem gate_low (gb input : List UInt8) (cap : Nat) (hg : gb.length ≤ 4294967296) (hi : input.length ≤ 4294967296)
    (hc : cap ≤ 4294967296) (q : BitVec 64) (hq : q.toNat < 2100448) : (gateState gb input cap).dmem.get? q = none := by
  have hl := imgW_len
  have hb := base_toNat
  have e1 : (imgW (mem0 gb input cap)).get? q = (mem0 gb input cap).get? q := by
    unfold imgW
    refine writeBytes_out _ _ _ _ (by omega) ?_
    unfold InRange
    bv_omega
  have e2 : (mem0 gb input cap).get? q = (memB gb cap).get? q :=
    writeBytes_out input _ _ _ (by omega) (by unfold InRange; bv_omega)
  have e3 : (memB gb cap).get? q = (memA cap).get? q :=
    writeBytes_out gb _ _ _ (by omega) (by unfold InRange; bv_omega)
  have n1 : ¬ InRange (BitVec.ofNat 64 8796093022208) cap q := by unfold InRange; bv_omega
  have n2 : ¬ InRange (BitVec.ofNat 64 stkA) 4194312 q := by
    show ¬ InRange (BitVec.ofNat 64 1099507433480) 4194312 q
    unfold InRange
    bv_omega
  have e4 : (memA cap).get? q = none := by
    unfold memA
    rw [fill_get _ _ _ cap (by omega), ite_eq_right n1, fill_get _ _ _ 4194312 (by omega), ite_eq_right n2]
    simp
  exact e1.trans (e2.trans (e3.trans e4))

/-- The registry's byte is not data memory in the gate's state: no block is live. -/
theorem gate_live (gb input : List UInt8) (cap : Nat) (hg : gb.length ≤ 4294967296) (hi : input.length ≤ 4294967296)
    (hc : cap ≤ 4294967296) (p : BitVec 64) : AllocModel.live (gateState gb input cap).dmem p = none := by
  have hr : (gateState gb input cap).dmem.get? regB = none := gate_low gb input cap hg hi hc _ (by decide)
  show (if _ then _ else _) = _
  exact ite_eq_right fun h => by rw [hr] at h; exact nomatch h.1

theorem args_gate (T : Target) (hT : T.image = image) (hg : T.guestBytes.length ≤ 2 ^ 32) (input : List UInt8)
    (hi : input.length ≤ 2 ^ 32) (cap : Nat) (hc : cap ≤ 2 ^ 32) :
    Args T stackBytes (gateState T.guestBytes input cap) ∧ inputOf (gateState T.guestBytes input cap) = input ∧
      capOf (gateState T.guestBytes input cap) = cap := by
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have e32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have hS : stackBytes = 4194304 := rfl
  rw [e32] at hg hi hc
  have hrsp : (rspOf (gateState T.guestBytes input cap)).toNat = 1099511627784 := rfl
  have hrdi : reg (gateState T.guestBytes input cap) .rdi = BitVec.ofNat 64 2199023255552 := rfl
  have hrdx : reg (gateState T.guestBytes input cap) .rdx = BitVec.ofNat 64 4398046511104 := rfl
  have hr8 : outOf (gateState T.guestBytes input cap) = BitVec.ofNat 64 8796093022208 := rfl
  have hrsi : (reg (gateState T.guestBytes input cap) .rsi).toNat = T.guestBytes.length := toNat_ofNat_lt (by omega)
  have hrcx : (reg (gateState T.guestBytes input cap) .rcx).toNat = input.length := toNat_ofNat_lt (by omega)
  have hr9 : capOf (gateState T.guestBytes input cap) = cap := toNat_ofNat_lt (by omega)
  have hwin : stackWin stackBytes (gateState T.guestBytes input cap) = BitVec.ofNat 64 stkA := by
    show BitVec.ofNat 64 1099511627784 - BitVec.ofNat 64 4194304 = BitVec.ofNat 64 stkA
    decide
  have hbase : (AllocModel.base : BitVec 64) = 0x20000#64 := rfl
  have hsize : (AllocModel.size : Nat) = 1 := rfl
  have tG : (BitVec.ofNat 64 2199023255552).toNat = 2199023255552 := rfl
  have tI : (BitVec.ofNat 64 4398046511104).toNat = 4398046511104 := rfl
  have tO : (BitVec.ofNat 64 8796093022208).toNat = 8796093022208 := rfl
  have tS : (BitVec.ofNat 64 stkA).toNat = 1099507433480 := rfl
  have tB : (0x20000#64).toNat = 131072 := rfl
  have hm : (gateState T.guestBytes input cap).dmem = imgW (mem0 T.guestBytes input cap) := rfl
  have hgu : BytesAt (gateState T.guestBytes input cap).dmem (BitVec.ofNat 64 2199023255552) T.guestBytes := by
    rw [hm, mem0]
    refine BytesAt.imgW (BytesAt.writeBytes (writeBytes_at T.guestBytes (memA cap) _ (by omega)) (by omega)
      (not_inRange_of_apart (by rw [tG, tI]; omega) (by rw [tG]; omega) (by rw [tI]; omega))) (by rw [tG]; omega)
      (by rw [tG, e64]; omega)
  have hin : BytesAt (gateState T.guestBytes input cap).dmem (BitVec.ofNat 64 4398046511104) input := by
    rw [hm]
    exact BytesAt.imgW (writeBytes_at input (memB T.guestBytes cap) _ (by omega)) (by rw [tI]; omega)
      (by rw [tI, e64]; omega)
  have hmap : ∀ {x : BitVec 64} {n : Nat}, Mapped (memA cap) x n →
      Mapped (gateState T.guestBytes input cap).dmem x n :=
    fun h => by
      rw [hm, mem0, memB]
      exact Mapped.imgW (EndGate.Mapped.writeBytes (EndGate.Mapped.writeBytes h _ _) _ _)
  have hout : Mapped (gateState T.guestBytes input cap).dmem (BitVec.ofNat 64 8796093022208) cap :=
    hmap (fill_mapped _ _ (by omega))
  have hstk : Mapped (gateState T.guestBytes input cap).dmem (BitVec.ofNat 64 stkA) 4194312 :=
    hmap (X86.NonVacuity.Mapped.fill (fill_mapped _ _ (by omega)) _ (by omega))
  have nw : ∀ {x : BitVec 64} {n : Nat}, x.toNat + n ≤ 18446744073709551616 → NoWrap x n := fun h => by
    unfold NoWrap; rw [e64]; exact h
  have ap : ∀ {x y : BitVec 64} {n k : Nat}, x.toNat + n ≤ y.toNat ∨ y.toNat + k ≤ x.toNat → Apart x n y k :=
    fun h => h
  refine ⟨⟨?_, hrsi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_,
    labels_low, by simp only [Nat.reducePow]; omega, by rw [hrcx]; simp only [Nat.reducePow]; omega,
    by rw [hr9]; simp only [Nat.reducePow]; omega, ?_, by rw [hwin, tS]; omega,
    fun q hq => gate_low _ _ _ hg hi hc q (by omega)⟩, ?_, hr9⟩
  · rw [hrdi]; exact hgu
  · rw [hrdx, hrcx]; exact Mapped.of_bytesAt hin
  · rw [hr8, hr9]; exact hout
  · rw [hrdi]; exact nw (by rw [tG]; omega)
  · rw [hrdx, hrcx]; exact nw (by rw [tI]; omega)
  · rw [hr8, hr9]; exact nw (by rw [tO]; omega)
  · rw [hr8, hr9, hrdi]; exact ap (by rw [tO, tG]; omega)
  · rw [hr8, hr9, hrdx, hrcx]; exact ap (by rw [tO, tI]; omega)
  · rw [hrdi, hwin, hS]; exact ap (by rw [tG, tS]; omega)
  · rw [hrdx, hrcx, hwin, hS]; exact ap (by rw [tI, tS]; omega)
  · rw [hr8, hr9, hwin, hS]; exact ap (by rw [tO, tS]; omega)
  · rw [hrdi, hbase, hsize]; exact ap (by rw [tG, tB]; omega)
  · rw [hrdx, hrcx, hbase, hsize]; exact ap (by rw [tI, tB]; omega)
  · rw [hr8, hr9, hbase, hsize]; exact ap (by rw [tO, tB]; omega)
  · refine ⟨by rw [hrsp, hS]; omega, by rw [hrsp, e64]; omega, ?_⟩
    have := hwin
    unfold stackWin at this
    rw [this, hS]
    exact hstk
  · rw [hwin, hS, hbase, hsize]; exact ap (by rw [tS, tB]; omega)
  · rw [hrsp]
  · rw [hT]; exact imgW_loaded _
  · rw [hT]; exact host0_atBinary
  · rw [hT, hwin, hS]; exact image_apart _ _ (.inl (by rw [tS]; omega))
  · rw [hT, hbase, hsize]; exact image_apart _ _ (.inr (by rw [tB]; omega))
  · rw [hT, hr8, hr9]; exact image_apart _ _ (.inl (by rw [tO]; omega))
  · intro p n hp
    rw [gate_live T.guestBytes input cap hg hi hc] at hp
    exact nomatch hp
  · show bytesOf _ (reg _ .rdx) (reg _ .rcx).toNat = input
    rw [hrdx, hrcx]
    exact bytesOf_of_bytesAt hin

end

/-! ## The gate -/

/-- **`Args` is satisfiable with the image loaded**: in a host of the program with libc's allocator, for any target
whose image is the program's, guest and input of at most `2^32` bytes and capacity up to `2^32`. -/
theorem args_satisfiable (T : Target) (hT : T.image = image) (hg : T.guestBytes.length ≤ 2 ^ 32)
    (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat) (hc : cap ≤ 2 ^ 32) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = prog ∧ Alloc.Libc ∧ ∃ m : MachineData,
      Args T stackBytes m ∧ ImageLoaded m ∧ inputOf m = input ∧ capOf m = cap := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := args_gate T hT hg input hi cap hc
  exact ⟨codeXHost, pool, rfl, codeLibc, _, ha, by show Loaded image _; rw [← hT]; exact ha.image, hin, hcap⟩

/-- **`Pre` is satisfiable** on every input of at most `2^32` bytes and capacity up to `2^32` where the specification
does not answer `Error::Prove`. -/
theorem pre_satisfiable (T : Target) (hT : T.image = image) (hg : T.guestBytes.length ≤ 2 ^ 32)
    (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat) (hc : cap ≤ 2 ^ 32)
    (hne : T.fvProve input cap ≠ .error T.proveErr) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = prog ∧ Alloc.Libc ∧ ∃ m : MachineData, Pre T stackBytes m := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := args_gate T hT hg input hi cap hc
  exact ⟨codeXHost, pool, rfl, codeLibc, _, ha, by rw [hin, hcap]; exact hne⟩

end

end X86.Pilot.EndGate
