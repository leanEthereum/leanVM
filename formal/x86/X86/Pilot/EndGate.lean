module

public import X86.Pilot.EndGateImage
public import X86.Pilot.NonVacuity
public import X86.Sym.ByteChain
public import X86.Cfg.EndStatement

/-!
# The end statement's precondition is satisfiable

The gate against an end statement that holds for want of a state (`X86.End.EndStatement`): in `NonVacuity`'s host of
the program (every data item at its address in the binary, libc's contracts at the traps, `codeLibc`), for any target
whose image and statics are the program's, any guest and input of at most `2^32` bytes and any capacity up to `2^32`, a
state satisfies `X86.End.Args` with `stackBytes` of stack, with the image loaded, that input and that capacity
(`args_satisfiable`); so `X86.End.PreS` is satisfiable on every such input the specification does not answer
`Error::Prove` (`pre_satisfiable`).

The state: the image's data pieces written at their addresses (`imgW`, from `dataBase`, below `2^22`), the pool's
statics zero (`statW`: `POOL`, `NUM_THREADS`, apart from every item of the image since distinct data pieces are
apart, `pieces_apart`; the `IN_TASK` byte at `2^44`, 16 bytes below the `%fs` base), the stack window below RSP
`2^40 + 8`, the guest at `2^41`, the input at `2^42`, the output buffer at `2^43`, the allocator's registry
`NonVacuity.pool`'s byte at `0x20000`; nothing below the image is data memory (`gate_low`), so the null page is free.

-/

namespace X86.Pilot.EndGate

open X86 X86.Code X86.Alloc X86.AllocModel X86.NonVacuity X86.End

@[expose] public section

section

attribute [local instance] codeXHost pool

/-! ## The image at its addresses -/

theorem addr_base : Host.addrOf dataOffset = Int64.ofNat dataBase :=
  (unitHost_addrOf (h := unit_lt) dataOffset).trans (Int64.sub_add_cancel _ _)

theorem base_toNat : (Host.addrOf dataOffset).toBitVec.toNat = dataBase := by
  rw [addr_base, Int64.toBitVec_ofNat']
  rfl

/-- The data pieces lie below `2^22`. -/
theorem data_low : dataBase + dataBytes ≤ 4194304 := by decide

/-- **An item of the image in the data pieces**: `u` bytes after their start, loaded wherever they are. -/
theorem piece_fact {l : Label} {ds : List Directive} {a : Nat} (h : Piece l ds a) :
    ∃ u, u + usizes ds ≤ usizes region ∧ Labels.label l = Host.addrOf dataOffset + .ofNat u ∧
      ∀ d, DirsAt d (Host.addrOf dataOffset) region → DirsAt d (Labels.label l) ds := by
  obtain ⟨hm, h0⟩ := h
  obtain ⟨j, t, ht⟩ := infix_of_mem hm
  have hne : ds ≠ [] := by rintro rfl; simp at h0
  have hjl : j ≤ region.length := Nat.le_of_not_lt fun hlt =>
    hne (List.append_eq_nil_iff.mp (ht.trans (List.drop_eq_nil_of_le (Nat.le_of_lt hlt)))).1
  have hsplit : region = region.take j ++ (ds ++ t) := by
    show dataPieces.flatten = (dataPieces.flatten).take j ++ (ds ++ t)
    rw [ht, List.take_append_drop]
  have hfree := region_free
  rw [hsplit, instrFree_append, instrFree_append] at hfree
  simp only [Bool.and_eq_true] at hfree
  obtain ⟨hf1, hf2, -⟩ := hfree
  have hsz := congrArg usizes hsplit
  rw [usizes_append, usizes_append] at hsz
  have htake : (region.take j).IsInfixAt Host.prog dataOffset := (List.take_prefix j region).trans region_in
  have haddr := Host.addrOf_span htake hf1
  rw [List.length_take_of_le hjl] at haddr
  have hin : ds.IsInfixAt Host.prog (dataOffset + j) := List.IsInfixAt.trans ⟨t, ht⟩ region_in hne
  have hlab := label_of_labelsAt labels_ok hin h0
  refine ⟨usizes (region.take j), by omega, hlab.trans haddr, fun d hd => ?_⟩
  rw [hsplit] at hd
  obtain ⟨-, h2⟩ := DirsAt.split hf1 hd
  rw [hlab, haddr]
  exact (DirsAt.split hf2 h2).1

/-- **An item's bytes lie in `[0x200CE0, 2^22)`.** -/
theorem piece_bounds {l : Label} {ds : List Directive} {a : Nat} (h : Piece l ds a) :
    dataBase ≤ (Labels.label l).toBitVec.toNat ∧
      (Labels.label l).toBitVec.toNat + usizes ds ≤ dataBase + dataBytes := by
  obtain ⟨u, hu, hl, -⟩ := piece_fact h
  have hr := region_size
  have hb := base_toNat
  have hd := data_low
  rw [hl, toBitVec_add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, hb]
  simp only [regionMax] at hr
  omega

/-! ## Distinct items are apart -/

/-- A directive is a label. -/
def isLabel : Directive → Bool
  | .label _ => true
  | _ => false

/-- **Each data piece's only label is its first directive.** -/
theorem pieces_once : dataPieces.all (fun ds => (ds.drop 1).all fun d => !isLabel d) = true := by decide +kernel

theorem take_usizes_le {L : List Directive} {a b : Nat} (h : a ≤ b) : usizes (L.take a) ≤ usizes (L.take b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, usizes_append]
  omega

/-- **An item's position in the data pieces**: its directives at `j`, its label the bytes before them after the
pieces' start. -/
theorem piece_pos {l : Label} {ds : List Directive} {a : Nat} (h : Piece l ds a) :
    ∃ j, ds.IsInfixAt region j ∧ Labels.label l = Host.addrOf dataOffset + .ofNat (usizes (region.take j)) ∧
      usizes (region.take j) + usizes ds ≤ usizes region := by
  obtain ⟨hm, h0⟩ := h
  obtain ⟨j, t, ht⟩ := infix_of_mem hm
  have hne : ds ≠ [] := by rintro rfl; simp at h0
  have hjl : j ≤ region.length := Nat.le_of_not_lt fun hlt =>
    hne (List.append_eq_nil_iff.mp (ht.trans (List.drop_eq_nil_of_le (Nat.le_of_lt hlt)))).1
  have hsplit : region = region.take j ++ (ds ++ t) := by
    show dataPieces.flatten = (dataPieces.flatten).take j ++ (ds ++ t)
    rw [ht, List.take_append_drop]
  have hfree := region_free
  rw [hsplit, instrFree_append, instrFree_append] at hfree
  simp only [Bool.and_eq_true] at hfree
  obtain ⟨hf1, -, -⟩ := hfree
  have hsz := congrArg usizes hsplit
  rw [usizes_append, usizes_append] at hsz
  have htake : (region.take j).IsInfixAt Host.prog dataOffset := (List.take_prefix j region).trans region_in
  have haddr := Host.addrOf_span htake hf1
  rw [List.length_take_of_le hjl] at haddr
  have hin : ds.IsInfixAt Host.prog (dataOffset + j) := List.IsInfixAt.trans ⟨t, ht⟩ region_in hne
  exact ⟨j, ⟨t, ht⟩, (label_of_labelsAt labels_ok hin h0).trans haddr, by omega⟩

/-- No label lies inside a data piece after its first directive. -/
theorem label_outside {ds : List Directive} {j k : Nat} {l : Label} (hm : ds ∈ dataPieces)
    (hj : ds.IsInfixAt region j) (hk : region[k]? = some (.label l)) (h1 : j < k) : j + ds.length ≤ k := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hall := List.all_eq_true.mp pieces_once ds hm
  have hx := List.isInfixAt_iff_getElem?.mp hj (k - j) (by omega)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt h1), hk] at hx
  have hmem : ds[k - j] ∈ ds.drop 1 :=
    List.mem_iff_getElem.mpr ⟨k - j - 1, by rw [List.length_drop]; omega, by
      rw [List.getElem_drop]
      congr 1
      omega⟩
  have := List.all_eq_true.mp hall _ hmem
  rw [← Option.some.inj hx] at this
  simp [isLabel] at this

/-- **Two items with different labels are apart.** -/
theorem pieces_apart {l1 l2 : Label} {ds1 ds2 : List Directive} {a1 a2 : Nat} (h1 : Piece l1 ds1 a1)
    (h2 : Piece l2 ds2 a2) (hne : l1 ≠ l2) :
    Apart (Labels.label l1).toBitVec (usizes ds1) (Labels.label l2).toBitVec (usizes ds2) := by
  obtain ⟨j1, i1, e1, s1⟩ := piece_pos h1
  obtain ⟨j2, i2, e2, s2⟩ := piece_pos h2
  have g1 : region[j1]? = some (.label l1) := by simpa using i1.getElem? (i := 0) h1.2
  have g2 : region[j2]? = some (.label l2) := by simpa using i2.getElem? (i := 0) h2.2
  have ord : ∀ {ja jb : Nat} {da : List Directive} {lb : Label}, da ∈ dataPieces → da.IsInfixAt region ja →
      region[jb]? = some (.label lb) → ja < jb → usizes (region.take ja) + usizes da ≤ usizes (region.take jb) := by
    intro ja jb da lb hm hi hk hlt
    have hle := label_outside hm hi hk hlt
    obtain ⟨t, ht⟩ := hi
    have e : region.take (ja + da.length) = region.take ja ++ da := by
      rw [List.take_add, ← ht, List.take_left]
    have hmono := take_usizes_le (L := region) hle
    rw [e, usizes_append] at hmono
    exact hmono
  have hb := base_toNat
  have hd := data_low
  have hr := region_size
  simp only [regionMax] at hr
  have t1 : (Labels.label l1).toBitVec.toNat = dataBase + usizes (region.take j1) := by
    rw [e1, toBitVec_add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  have t2 : (Labels.label l2).toBitVec.toNat = dataBase + usizes (region.take j2) := by
    rw [e2, toBitVec_add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  unfold Apart
  rcases Nat.lt_trichotomy j1 j2 with h | h | h
  · have := ord h1.1 i1 g2 h
    omega
  · subst h
    rw [g1] at g2
    cases g2
    exact absurd rfl hne
  · have := ord h2.1 i2 g1 h
    omega

/-- No item of `t` is labeled `x`. -/
def labelsAvoid (x : Label) : DataTree → Bool
  | .leaf => true
  | .node l _ lab _ _ _ r => labelsAvoid x l && lab != x && labelsAvoid x r

theorem all_of_labelsAvoid {x : Label} : ∀ {t : DataTree}, labelsAvoid x t = true → t.All fun l _ _ => l ≠ x
  | .leaf, _ => trivial
  | .node l _ lab _ _ _ r, h => by
    simp only [labelsAvoid, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨all_of_labelsAvoid h.1.1, h.1.2, all_of_labelsAvoid h.2⟩

/-- The writable statics are data pieces. -/
theorem statics_pieces : statics.All Piece := by
  unfold statics
  refine ⟨⟨trivial, ?_, trivial⟩, ?_, trivial⟩ <;> piece_item

/-- **Every item of the image is apart from a static.** -/
theorem image_apart_static {x : Label} {dx : List Directive} {ax : Nat} (hx : Piece x dx ax)
    (havoid : labelsAvoid x image = true) :
    image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (Labels.label x).toBitVec (usizes dx) :=
  (image_pieces.and (all_of_labelsAvoid havoid)).imp fun _ _ _ h => pieces_apart h.1 hx h.2

/-- The image's data pieces written at their addresses. -/
@[irreducible] noncomputable def imgW (d : DataMem) : DataMem :=
  writeBytes d (Host.addrOf dataOffset).toBitVec (dirBytes (Host.addrOf dataOffset) region)

theorem imgW_len : (dirBytes (Host.addrOf dataOffset) region).length ≤ dataBytes := by
  rw [dirBytes_length _ region_free]
  exact region_size

/-- **The image is loaded** in `imgW d`. -/
theorem imgW_loaded (d : DataMem) : Loaded image (imgW d) := by
  have hd : DirsAt (imgW d) (Host.addrOf dataOffset) region := by
    unfold imgW
    exact dirsAt_of_bytesAt region_free (writeBytes_at _ _ _ (by have := imgW_len; have := data_low; omega))
  exact image_pieces.imp fun _ _ _ h => by
    obtain ⟨-, -, -, hl⟩ := piece_fact h
    exact hl _ hd

/-- `imgW` keeps every byte from `2^22`. -/
theorem imgW_get (d : DataMem) {q : BitVec 64} (hq : 4194304 ≤ q.toNat) : (imgW d).get? q = d.get? q := by
  have hl := imgW_len
  have hd := data_low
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
theorem image_apart (x : BitVec 64) (n : Nat) (h : 4194304 ≤ x.toNat ∨ x.toNat + n ≤ dataBase) :
    image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) x n :=
  image_pieces.imp fun _ _ _ hp => by
    have := piece_bounds hp
    have := data_low
    unfold Apart
    omega

/-- **Every label of the program is below `2^32`** in the host (below `2^22`). -/
theorem labels_low (l : Label) (k : Nat) (hk : Host.prog[k]? = some (.label l)) :
    (Labels.label l).toBitVec.toNat < 2 ^ 32 := by
  rw [label_eq_addrOf (findIdx?_of_labelsAt labels_ok hk)]
  have hsb := sizeBefore_le_length ((unitLayout 0).apply prog) k
  rw [apply_length, prog_length, u_end] at hsb
  rw [show Host.addrOf k = _ from unitHost_addrOf (h := unit_lt) k, u_data]
  have e : (Int64.ofNat dataBase - Int64.ofNat codeBytes : Int64) = Int64.ofNat (dataBase - codeBytes) := by decide
  have hc : codeBytes ≤ dataBase ∧ dataBase + dataBytes < 2 ^ 32 := by decide
  rw [e, Int64.toBitVec_add, Int64.toBitVec_ofNat', Int64.toBitVec_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [Nat.reducePow] at hc ⊢
  omega

/-! ## The pool's statics -/

/-- `POOL` and `NUM_THREADS`: data pieces with distinct labels, both below `2^22`. -/
theorem statics_facts : (∃ a, Piece poolLabel Static.Stable_parallel_POOL a) ∧
    ∃ a, Piece numThreadsLabel Static.Stable_parallel_NUM_THREADS a := by
  obtain ⟨⟨-, hp, -⟩, hn, -⟩ := statics_pieces
  exact ⟨⟨_, hp⟩, ⟨_, hn⟩⟩

theorem pool_size : usizes Static.Stable_parallel_POOL = 72 := by decide +kernel

theorem num_size : usizes Static.Stable_parallel_NUM_THREADS = 8 := by decide +kernel

/-- The statics' addresses: within the data pieces, apart. -/
theorem statics_low : dataBase ≤ poolAddr.toNat ∧ poolAddr.toNat + 72 ≤ 4194304 ∧ dataBase ≤ numThreadsAddr.toNat ∧
    numThreadsAddr.toNat + 8 ≤ 4194304 ∧ Apart poolAddr 72 numThreadsAddr 8 := by
  obtain ⟨⟨_, hp⟩, ⟨_, hn⟩⟩ := statics_facts
  have bp := piece_bounds hp
  have bn := piece_bounds hn
  have ap := pieces_apart hp hn (by decide)
  rw [pool_size] at bp ap
  rw [num_size] at bn ap
  have := data_low
  unfold poolAddr numThreadsAddr
  exact ⟨bp.1, by omega, bn.1, by omega, ap⟩

/-- **Every item of the image is apart from `POOL` and from `NUM_THREADS`.** -/
theorem image_apart_statics : image.All fun l ds _ =>
    Apart (Labels.label l).toBitVec (usizes ds) poolAddr 72 ∧
      Apart (Labels.label l).toBitVec (usizes ds) numThreadsAddr 8 := by
  obtain ⟨⟨_, hp⟩, ⟨_, hn⟩⟩ := statics_facts
  have h1 := image_apart_static hp (by decide +kernel)
  have h2 := image_apart_static hn (by decide +kernel)
  rw [pool_size] at h1
  rw [num_size] at h2
  exact h1.and h2

/-! ## The state -/

/-- The bytes `2^40 + 8 - stackBytes` from which the stack window starts. -/
abbrev stkA : Nat := 1099507433480

/-- The thread's `IN_TASK` byte: `2^44`, 16 bytes below its `%fs` base. -/
def tlsA : Nat := 17592186044416

theorem tlsA_eq : tlsA = 17592186044416 := rfl

/-- The pool's statics zero: `POOL`, `NUM_THREADS` and the `IN_TASK` byte. -/
noncomputable def statW (d : DataMem) : DataMem :=
  fill (fill (fill d poolAddr 72) numThreadsAddr 8) (BitVec.ofNat 64 tlsA) 1

theorem statW_get (d : DataMem) {q : BitVec 64} (hp : ¬ InRange poolAddr 72 q) (hn : ¬ InRange numThreadsAddr 8 q)
    (ht : ¬ InRange (BitVec.ofNat 64 tlsA) 1 q) : (statW d).get? q = d.get? q := by
  unfold statW
  rw [fill_get _ _ _ 1 (by decide), ite_eq_right ht, fill_get _ _ _ 8 (by decide), ite_eq_right hn,
    fill_get _ _ _ 72 (by decide), ite_eq_right hp]

/-- `statW` keeps every byte below the image and every byte from `2^22` but the `IN_TASK` byte. -/
theorem statW_keep (d : DataMem) {q : BitVec 64} (hq : q.toNat < dataBase ∨ (4194304 ≤ q.toNat ∧ q.toNat ≠ tlsA)) :
    (statW d).get? q = d.get? q := by
  obtain ⟨h1, h2, h3, h4, -⟩ := statics_low
  have ht := tlsA_eq
  refine statW_get d ?_ ?_ ?_ <;> unfold InRange <;> bv_omega

/-- The stack window and the output buffer, zero. -/
def memA (cap : Nat) : DataMem := fill (fill ∅ (BitVec.ofNat 64 stkA) 4194312) (BitVec.ofNat 64 8796093022208) cap

/-- With the guest. -/
def memB (gb : List UInt8) (cap : Nat) : DataMem := writeBytes (memA cap) (BitVec.ofNat 64 2199023255552) gb

/-- The memory before the image: with the input. -/
def mem0 (gb input : List UInt8) (cap : Nat) : DataMem := writeBytes (memB gb cap) (BitVec.ofNat 64 4398046511104) input

/-- **The gate's state**: RSP `2^40 + 8`, the guest at `2^41`, the input at `2^42`, the output at `2^43`, the `%fs`
base `2^44 + 16`, the pool's statics zero. -/
noncomputable def gateState (gb input : List UInt8) (cap : Nat) : MachineData where
  regs :=
    { rsp := UInt64.ofNat 1099511627784, rdi := UInt64.ofNat 2199023255552, rsi := UInt64.ofNat gb.length,
      rdx := UInt64.ofNat 4398046511104, rcx := UInt64.ofNat input.length, r8 := UInt64.ofNat 8796093022208,
      r9 := UInt64.ofNat cap, fsBase := UInt64.ofNat 17592186044432 }
  dmem := statW (imgW (mem0 gb input cap))

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- No byte below the image's is data memory in the gate's state. -/
theorem gate_low (gb input : List UInt8) (cap : Nat) (hg : gb.length ≤ 4294967296) (hi : input.length ≤ 4294967296)
    (hc : cap ≤ 4294967296) (q : BitVec 64) (hq : q.toNat < dataBase) :
    (gateState gb input cap).dmem.get? q = none := by
  have hl := imgW_len
  have hb := base_toNat
  have hd := data_low
  have e0 : (statW (imgW (mem0 gb input cap))).get? q = (imgW (mem0 gb input cap)).get? q := statW_keep _ (.inl hq)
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
  exact e0.trans (e1.trans (e2.trans (e3.trans e4)))

/-- The registry's byte is not data memory in the gate's state: no block is live. -/
theorem gate_live (gb input : List UInt8) (cap : Nat) (hg : gb.length ≤ 4294967296) (hi : input.length ≤ 4294967296)
    (hc : cap ≤ 4294967296) (p : BitVec 64) : AllocModel.live (gateState gb input cap).dmem p = none := by
  have hr : (gateState gb input cap).dmem.get? regB = none := gate_low gb input cap hg hi hc _ (by decide)
  show (if _ then _ else _) = _
  exact ite_eq_right fun h => by rw [hr] at h; exact nomatch h.1

theorem Mapped.statW {d : DataMem} {x : BitVec 64} {n : Nat} (h : Mapped d x n) :
    Mapped (EndGate.statW d) x n := by
  unfold EndGate.statW
  exact X86.NonVacuity.Mapped.fill (X86.NonVacuity.Mapped.fill (X86.NonVacuity.Mapped.fill h _ (by decide)) _
    (by decide)) _ (by decide)

theorem BytesAt.statW {d : DataMem} {x : BitVec 64} {xs : List UInt8} (h : BytesAt d x xs) (hx : 4194304 ≤ x.toNat)
    (hnw : x.toNat + xs.length ≤ tlsA) : BytesAt (EndGate.statW d) x xs := fun i hi => by
  have ht := tlsA_eq
  rw [statW_keep d (.inr ⟨by bv_omega, by bv_omega⟩)]
  exact h i hi

/-- **The image is loaded** in the gate's memory: the statics lie apart from it. -/
theorem loaded_statW (d : DataMem) : Loaded image (statW (imgW d)) := by
  obtain ⟨-, p2, -, n2, -⟩ := statics_low
  refine Loaded.of_sameOutside (imgW_loaded d)
    (R := fun q => InRange poolAddr 72 q ∨ InRange numThreadsAddr 8 q ∨ InRange (BitVec.ofNat 64 tlsA) 1 q)
    (fun q hq => statW_get _ (fun h => hq (.inl h)) (fun h => hq (.inr (.inl h))) (fun h => hq (.inr (.inr h)))) ?_
  refine ((image_apart_statics.and image_pieces).and (image_apart (BitVec.ofNat 64 tlsA) 1 (.inl (by decide)))).imp
    fun l ds _ h i hi hR => ?_
  obtain ⟨⟨⟨ap, an⟩, hp⟩, at'⟩ := h
  have ht := tlsA_eq
  have hb := piece_bounds hp
  have hd := data_low
  rcases hR with hR | hR | hR
  · exact not_inRange_of_apart ap (by omega) (by omega) i hi hR
  · exact not_inRange_of_apart an (by omega) (by omega) i hi hR
  · exact not_inRange_of_apart at' (by omega) (by decide) i hi hR

/-- **The thread count is 0** in the gate's state. -/
theorem gate_single (gb input : List UInt8) (cap : Nat) : numThreads (gateState gb input cap) ≤ 1 := by
  obtain ⟨-, -, n1, n2, -⟩ := statics_low
  have ht := tlsA_eq
  have hz : ∀ t < 8, (gateState gb input cap).dmem.get? (numThreadsAddr + BitVec.ofNat 64 t) = some 0 := by
    intro t ht
    have a1 : ¬ InRange (BitVec.ofNat 64 tlsA) 1 (numThreadsAddr + BitVec.ofNat 64 t) := by unfold InRange; bv_omega
    have a2 : InRange numThreadsAddr 8 (numThreadsAddr + BitVec.ofNat 64 t) := by unfold InRange; bv_omega
    show (statW _).get? _ = _
    unfold statW
    rw [fill_get _ _ _ 1 (by decide), ite_eq_right a1, fill_get _ _ _ 8 (by decide), ite_eq_left a2]
  have hw : word (gateState gb input cap).dmem numThreadsAddr = 0 := by
    rw [word_eq fun t ht => by rw [hz t ht]; rfl]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
      hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), Option.getD_some]
    rfl
  unfold numThreads
  rw [hw]
  decide

theorem args_gate (T : Target) (hT : T.image = image) (hTs : T.statics = statics)
    (hg : T.guestBytes.length ≤ 2 ^ 32) (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat)
    (hc : cap ≤ 2 ^ 32) :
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
  have hm : (gateState T.guestBytes input cap).dmem = statW (imgW (mem0 T.guestBytes input cap)) := rfl
  have hgu : BytesAt (gateState T.guestBytes input cap).dmem (BitVec.ofNat 64 2199023255552) T.guestBytes := by
    rw [hm, mem0]
    refine BytesAt.statW (BytesAt.imgW (BytesAt.writeBytes (writeBytes_at T.guestBytes (memA cap) _ (by omega))
      (by omega) (not_inRange_of_apart (by rw [tG, tI]; omega) (by rw [tG]; omega) (by rw [tI]; omega)))
      (by rw [tG]; omega) (by rw [tG, e64]; omega)) (by rw [tG]; omega) (by rw [tG, tlsA_eq]; omega)
  have hin : BytesAt (gateState T.guestBytes input cap).dmem (BitVec.ofNat 64 4398046511104) input := by
    rw [hm]
    exact BytesAt.statW (BytesAt.imgW (writeBytes_at input (memB T.guestBytes cap) _ (by omega)) (by rw [tI]; omega)
      (by rw [tI, e64]; omega)) (by rw [tI]; omega) (by rw [tI, tlsA_eq]; omega)
  have hmap : ∀ {x : BitVec 64} {n : Nat}, Mapped (memA cap) x n →
      Mapped (gateState T.guestBytes input cap).dmem x n :=
    fun h => by
      rw [hm, mem0, memB]
      exact Mapped.statW (Mapped.imgW (EndGate.Mapped.writeBytes (EndGate.Mapped.writeBytes h _ _) _ _))
  obtain ⟨p1, p2, n1, n2, apn⟩ := statics_low
  have hd := data_low
  have hdb : 131073 ≤ dataBase := by decide
  have tT : (BitVec.ofNat 64 tlsA).toNat = tlsA := rfl
  have ht := tlsA_eq
  have hta : inTaskAddr (gateState T.guestBytes input cap) = BitVec.ofNat 64 tlsA := by
    show (UInt64.ofNat 17592186044432).toBitVec + (X86.Code.tpoffs inTaskLabel).toBitVec = BitVec.ofNat 64 tlsA
    decide +kernel
  have hout : Mapped (gateState T.guestBytes input cap).dmem (BitVec.ofNat 64 8796093022208) cap :=
    hmap (fill_mapped _ _ (by omega))
  have hstk : Mapped (gateState T.guestBytes input cap).dmem (BitVec.ofNat 64 stkA) 4194312 :=
    hmap (X86.NonVacuity.Mapped.fill (fill_mapped _ _ (by omega)) _ (by omega))
  have nw : ∀ {x : BitVec 64} {n : Nat}, x.toNat + n ≤ 18446744073709551616 → NoWrap x n := fun h => by
    unfold NoWrap; rw [e64]; exact h
  have ap : ∀ {x y : BitVec 64} {n k : Nat}, x.toNat + n ≤ y.toNat ∨ y.toNat + k ≤ x.toNat → Apart x n y k :=
    fun h => h
  refine ⟨⟨?_, hrsi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    labels_low, by simp only [Nat.reducePow]; omega, by rw [hrcx]; simp only [Nat.reducePow]; omega,
    by rw [hrcx]; simp only [maxInputBytes, Nat.reducePow]; omega,
    by rw [hr9]; simp only [Nat.reducePow]; omega, ?_, by rw [hwin, tS]; omega,
    fun q hq => gate_low _ _ _ hg hi hc q (by omega), ?_, ?_, ?_, ?_, ?_⟩, ?_, hr9⟩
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
  · rw [hT]; exact loaded_statW _
  · rw [hT]; exact host0_atBinary
  · rw [hTs]; exact host0_staticsAtBinary
  · rw [hT, hwin, hS]; exact image_apart _ _ (.inl (by rw [tS]; omega))
  · rw [hT, hbase, hsize]; exact image_apart _ _ (.inr (by rw [tB]; omega))
  · rw [hT, hr8, hr9]; exact image_apart _ _ (.inl (by rw [tO]; omega))
  · intro p n hp
    rw [gate_live T.guestBytes input cap hg hi hc] at hp
    exact nomatch hp
  · intro a n ha
    simp only [staticsOf, hta, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨?_, nw (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hm]; unfold statW
        exact X86.NonVacuity.Mapped.fill (X86.NonVacuity.Mapped.fill (fill_mapped _ _ (by decide)) _ (by decide)) _
          (by decide)
      · rw [hwin, hS]; exact ap (by rw [tS]; omega)
      · rw [hbase, hsize]; exact ap (by rw [tB]; omega)
      · rw [hr8, hr9]; exact ap (by rw [tO]; omega)
      · rw [hrdi]; exact ap (by rw [tG]; omega)
      · rw [hrdx, hrcx]; exact ap (by rw [tI]; omega)
      · rw [hT]; exact image_apart_statics.imp fun _ _ _ h => h.1
    · refine ⟨?_, nw (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hm]; unfold statW
        exact X86.NonVacuity.Mapped.fill (fill_mapped _ _ (by decide)) _ (by decide)
      · rw [hwin, hS]; exact ap (by rw [tS]; omega)
      · rw [hbase, hsize]; exact ap (by rw [tB]; omega)
      · rw [hr8, hr9]; exact ap (by rw [tO]; omega)
      · rw [hrdi]; exact ap (by rw [tG]; omega)
      · rw [hrdx, hrcx]; exact ap (by rw [tI]; omega)
      · rw [hT]; exact image_apart_statics.imp fun _ _ _ h => h.2
    · refine ⟨?_, nw (by rw [tT]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hm]; unfold statW
        exact fill_mapped _ _ (by decide)
      · rw [hwin, hS]; exact ap (by rw [tS, tT]; omega)
      · rw [hbase, hsize]; exact ap (by rw [tB, tT]; omega)
      · rw [hr8, hr9]; exact ap (by rw [tO, tT]; omega)
      · rw [hrdi]; exact ap (by rw [tG, tT]; omega)
      · rw [hrdx, hrcx]; exact ap (by rw [tI, tT]; omega)
      · rw [hT]; exact image_apart _ _ (.inl (by rw [tT]; omega))
  · refine ⟨apn, ?_, ?_⟩ <;> rw [hta] <;> exact ap (by rw [tT]; omega)
  · intro i hi
    have hi' : i < 72 := by unfold poolIdleOff at hi; omega
    have a1 : ¬ InRange (BitVec.ofNat 64 tlsA) 1 (poolAddr + BitVec.ofNat 64 i) := by unfold InRange; bv_omega
    have a2 : ¬ InRange numThreadsAddr 8 (poolAddr + BitVec.ofNat 64 i) := by
      unfold Apart at apn
      unfold InRange
      bv_omega
    have a3 : InRange poolAddr 72 (poolAddr + BitVec.ofNat 64 i) := by unfold InRange; bv_omega
    rw [hm]
    unfold statW
    rw [fill_get _ _ _ 1 (by decide), ite_eq_right a1, fill_get _ _ _ 8 (by decide), ite_eq_right a2,
      fill_get _ _ _ 72 (by decide), ite_eq_left a3]
  · rw [hta, hm]
    unfold statW
    rw [fill_get _ _ _ 1 (by decide), ite_eq_left (by unfold InRange; decide)]
  · intro q n hq
    rw [gate_live T.guestBytes input cap hg hi hc] at hq
    exact nomatch hq
  · show bytesOf _ (reg _ .rdx) (reg _ .rcx).toNat = input
    rw [hrdx, hrcx]
    exact bytesOf_of_bytesAt hin

end

/-! ## The gate -/

/-- **`Args` is satisfiable with the image loaded**: in a host of the program with libc's allocator, for any target
whose image and statics are the program's, guest and input of at most `2^32` bytes and capacity up to `2^32`. -/
theorem args_satisfiable (T : Target) (hT : T.image = image) (hTs : T.statics = statics)
    (hg : T.guestBytes.length ≤ 2 ^ 32) (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat)
    (hc : cap ≤ 2 ^ 32) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = prog ∧ Alloc.Libc ∧ ∃ m : MachineData,
      Args T stackBytes m ∧ ImageLoaded m ∧ inputOf m = input ∧ capOf m = cap := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := args_gate T hT hTs hg input hi cap hc
  exact ⟨codeXHost, pool, rfl, codeLibc, _, ha, by show Loaded image _; rw [← hT]; exact ha.image, hin, hcap⟩

/-- **`Pre` is satisfiable** on every input of at most `2^32` bytes and capacity up to `2^32` where the specification
does not answer `Error::Prove`. -/
theorem pre_satisfiable (T : Target) (hT : T.image = image) (hTs : T.statics = statics)
    (hg : T.guestBytes.length ≤ 2 ^ 32) (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat)
    (hc : cap ≤ 2 ^ 32)
    (hne : T.fvProve input cap ≠ .error T.proveErr) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = prog ∧ Alloc.Libc ∧ ∃ m : MachineData, PreS T stackBytes m := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := args_gate T hT hTs hg input hi cap hc
  exact ⟨codeXHost, pool, rfl, codeLibc, _, ⟨ha, by rw [hin, hcap]; exact hne⟩, gate_single _ _ _⟩

end

end X86.Pilot.EndGate
