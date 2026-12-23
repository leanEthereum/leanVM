module

public import ProverAsm.Bus.X64.Rms.Cuts
public import ProverAsm.Bus.X64.FoldWindow.Step
public import ProverAsm.Bus.X64.Products.Defs

/-!
# `round_message_scalar`'s window: what the entry gives

- the objects the window reads (`objs`: the environment's block and words, the runs' `Vec` and
  buffer, the `SplitEq`'s header and its `lo` and `hi`, the summand's environment, the rows' `Vec`
  and buffer) are within `inputs` (`RmsEnvAt`), so off the stack and apart from the message
  (`Inp.obj`);
- `Inp`: the entry state unpacked, the objects' words (`aA` … `qA`, the entry memory's words);
- the window's memory: the outer memory `Out` (the stack below the frame), the memory it may change
  `W` (the scratch stack and the message); `Bs`, what every cut carries.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.FoldWindow (ptr_word usize_some vec_some bytes_some lab)
open ProverAsm.Bus.X64 (word_of_usizeAt bytes_of_usizeAt)
open ProverAsm.Commit.X64 (word_of_bytes)

@[expose] public section

/-! ## The objects -/

/-- The environment's words, as the entry's memory holds them: the window width's word (`aA`), the
full pairs' (`bA`), the runs' `Vec` (`cA`), the `SplitEq` (`eA`), the summand's environment (`wA`);
the runs' buffer (`pA`), `lo`'s (`loA`) and `hi`'s (`hiA`), the rows' `Vec` (`vA`) and buffer (`qA`). -/
def aA (m0 : MachineData) : BitVec 64 := word m0.dmem (reg m0 .rsi)
def bA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (reg m0 .rsi) 8)
def cA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (reg m0 .rsi) 16)
def eA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (reg m0 .rsi) 24)
def wA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (reg m0 .rsi) 32)
def pA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (cA m0) 8)
def loA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (eA m0) 8)
def hiA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (eA m0) 32)
def vA (m0 : MachineData) : BitVec 64 := word m0.dmem (wA m0)
def qA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (vA m0) 8)

/-- The objects the window reads, address and size. -/
def objs (m0 : MachineData) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E) :
    List (BitVec 64 × Nat) :=
  [(reg m0 .rsi, 40), (aA m0, 8), (bA m0, 8), (cA m0, 24), (pA m0, 16 * identity.length), (eA m0, 48),
    (off (eA m0) 72, 8), (loA m0, 24 * eq.lo.size), (hiA m0, 24 * eq.hi.size), (wA m0, 8), (vA m0, 24),
    (qA m0, 24 * values.size)]

/-- An object the window reads: not wrapping, data memory, off the stack and the message. -/
def Obj (S : Nat) (m0 : MachineData) (a : BitVec 64) (len : Nat) : Prop :=
  NoWrap a len ∧ Mapped m0.dmem a len ∧
    ∀ i < len, ¬scratchRet m0 S (off a i) ∧ ¬InRange (reg m0 .rdi) 96 (off a i)

/-- The window: its first pair and its end. -/
abbrev lo (R index : Nat) : Nat := index * R
abbrev hi (R fullPairs index : Nat) : Nat := min (index * R + R) fullPairs

end

/-! ## The entry state -/

@[expose] public section
variable [Kraken.Labels] {S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {inputs : BitVec 64 → Prop} {m0 : MachineData}

/-- **The entry state, unpacked.** -/
structure Inp (S R fullPairs : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (index : Nat) (m0 : MachineData) : Prop where
  df : m0.df = false
  stack : StackOk m0 S
  rsp8 : (rspOf m0).toNat % 16 = 8
  rodata : RodataPre S productsRodata [(reg m0 .rdi, 96)] m0
  msgMap : Mapped m0.dmem (reg m0 .rdi) 96
  msgOff : OffStack m0 S (reg m0 .rdi) 96
  idx : (reg m0 .rdx).toNat = index
  R0 : 0 < R
  R10 : R ≤ 2 ^ 10
  start : index * R ≤ fullPairs
  size : 24 * values.size < 2 ^ 63
  sorted : Sorted identity
  bits : eq.loBits < 64
  pairs : 8 * fullPairs ≤ values.size
  envA : PtrAt m0.dmem (reg m0 .rsi) (aA m0)
  envB : PtrAt m0.dmem (off (reg m0 .rsi) 8) (bA m0)
  envC : PtrAt m0.dmem (off (reg m0 .rsi) 16) (cA m0)
  envE : PtrAt m0.dmem (off (reg m0 .rsi) 24) (eA m0)
  envW : PtrAt m0.dmem (off (reg m0 .rsi) 32) (wA m0)
  wR : UsizeAt m0.dmem (aA m0) R
  wP : UsizeAt m0.dmem (bA m0) fullPairs
  runsV : VecAt m0.dmem (cA m0) (pA m0) identity.length
  runs : RangesAt m0.dmem (pA m0) identity
  loV : VecEAt m0.dmem (eA m0) (loA m0) eq.lo.toList
  hiV : VecEAt m0.dmem (off (eA m0) 24) (hiA m0) eq.hi.toList
  loBits : UsizeAt m0.dmem (off (eA m0) 72) eq.loBits
  rowsP : PtrAt m0.dmem (wA m0) (vA m0)
  rowsV : VecEAt m0.dmem (vA m0) (qA m0) values.toList
  obj : ∀ o ∈ objs m0 identity eq values, Obj S m0 o.1 o.2

omit [Kraken.Labels] in
theorem words_some {d : DataMem} {a : BitVec 64} {k : Nat} (h : ∀ w < k, ∃ n, UsizeAt d (off a (8 * w)) n)
    {i : Nat} (hi : i < 8 * k) : (d.get? (off a i)).isSome := by
  obtain ⟨n, hn⟩ := h (i / 8) (by omega)
  have := usize_some hn (i := i % 8) (by omega)
  rwa [off, addr_add, show 8 * (i / 8) + i % 8 = i by omega] at this

omit [Kraken.Labels] in
theorem esAt_some {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) {i : Nat}
    (hi : i < 24 * xs.length) : (d.get? (off a i)).isSome := by
  have hl : (xs.flatMap E.toBytes).length = 24 * xs.length := by
    rw [ProductsInto.flatMap_length_uniform _ ProductsInto.E.toBytes_length]
  exact bytes_some h.2 (by rw [hl]; exact hi)

theorem pre_inp (hpre : RmsPre S R fullPairs identity eq values index inputs m0) :
    Inp S R fullPairs identity eq values index m0 := by
  obtain ⟨⟨hdf, hst, h16, hro, -, hR, hout, -, hin⟩, hix, hR0, hR10, hst0, hsz, hs, hbits, hpairs⟩ := hpre
  obtain ⟨hmap, hoff⟩ := hout _ (List.mem_singleton_self _)
  obtain ⟨a, b, c, e, w, v, e0, e8, e16, e24, e32, ha, hb, ⟨p, hcv, hcr, wc, wp⟩,
    ⟨⟨⟨lp0, hlo0⟩, ⟨hp0, hhi0⟩, hbits'⟩, we, lp, hp, hlo, hhi, wlo, whi⟩, ev, ⟨q, hv, wv, wq⟩,
    n0, n1, n2, n3, n4, n5, n6, wenv, wa, wb, ww⟩ := hR _ fun _ _ => rfl
  have ea : aA m0 = a := ptr_word e0
  have eb : bA m0 = b := ptr_word e8
  have ec : cA m0 = c := ptr_word e16
  have ee : eA m0 = e := ptr_word e24
  have ew : wA m0 = w := ptr_word e32
  have ev' : vA m0 = v := by rw [vA, ew]; exact ptr_word ev
  have ep : pA m0 = p := by
    obtain ⟨_, -, h8, -⟩ := hcv; rw [pA, ec]; exact ptr_word h8
  have elo : loA m0 = lp := by
    obtain ⟨⟨_, -, h8, -⟩, -⟩ := hlo; rw [loA, ee]; exact ptr_word h8
  have ehi : hiA m0 = hp := by
    obtain ⟨⟨_, -, h8, -⟩, -⟩ := hhi; rw [hiA, ee]
    have := ptr_word h8; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have eq' : qA m0 = q := by
    obtain ⟨⟨_, -, h8, -⟩, -⟩ := hv; rw [qA, ev']; exact ptr_word h8
  have hobj : ∀ a len, NoWrap a len → (∀ i < len, (m0.dmem.get? (off a i)).isSome) →
      Within inputs a len → Obj S m0 a len := fun a len hnw hm hi =>
    ⟨hnw, hm, fun i h => ⟨(hin _ (hi i h)).1, fun h' => (hin _ (hi i h)).2 ⟨_, List.mem_singleton_self _, h'⟩⟩⟩
  refine ⟨hdf, hst, h16, hro, hmap, hoff, hix, hR0, hR10, hst0, hsz, hs, hbits, hpairs,
    ea ▸ e0, eb ▸ e8, ec ▸ e16, ee ▸ e24, ew ▸ e32, ea ▸ ha, eb ▸ hb, ec ▸ ep ▸ hcv, ep ▸ hcr,
    ee ▸ elo ▸ hlo, ee ▸ ehi ▸ hhi, ee ▸ hbits', ew ▸ ev' ▸ ev, ev' ▸ eq' ▸ hv, ?_⟩
  simp only [objs, List.mem_cons, List.not_mem_nil, or_false]
  rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact hobj _ _ n0 (fun i hi => words_some (k := 5) (fun t ht => by
      match t, ht with
      | 0, _ => exact ⟨_, by rw [show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off]]; exact e0⟩
      | 1, _ => exact ⟨_, e8⟩
      | 2, _ => exact ⟨_, e16⟩
      | 3, _ => exact ⟨_, e24⟩
      | 4, _ => exact ⟨_, e32⟩) hi) wenv
  · rw [ea]; exact hobj _ _ n1 (fun i hi => usize_some ha hi) wa
  · rw [eb]; exact hobj _ _ n2 (fun i hi => usize_some hb hi) wb
  · rw [ec]; exact hobj _ _ n3 (fun i hi => vec_some hcv hi) wc
  · rw [ep]; exact hobj _ _ hcr.1 (fun i hi => Coarsen.ranges_mapped hcr i hi) wp
  · rw [ee]; exact hobj _ _ (by unfold NoWrap at n4 ⊢; simp only; omega) (fun i hi => by
      rcases Nat.lt_or_ge i 24 with h | h
      · exact vec_some hlo.1 h
      · have := vec_some hhi.1 (i := i - 24) (by omega)
        rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + (i - 24) = i by omega] at this)
      (fun i hi => we i (by omega))
  · rw [ee]
    have hnw : NoWrap (off e 72) 8 := by
      unfold NoWrap at n4 ⊢; rw [off, toNat_add_ofNat _ _ (by omega)]; omega
    refine hobj _ _ hnw (fun i hi => usize_some hbits' hi) (fun i hi => ?_)
    have := we (72 + i) (by omega)
    simp only [off] at this ⊢
    rwa [addr_add]
  · rw [elo]; exact hobj _ _ (by have := hlo.2.1; simpa using this)
      (fun i hi => esAt_some hlo.2 (by simpa using hi)) wlo
  · rw [ehi]; exact hobj _ _ (by have := hhi.2.1; simpa using this)
      (fun i hi => esAt_some hhi.2 (by simpa using hi)) whi
  · rw [ew]; exact hobj _ _ n5 (fun i hi => usize_some ev hi) ww
  · rw [ev']; exact hobj _ _ n6 (fun i hi => vec_some hv.1 (by simpa using hi)) wv
  · rw [eq']; exact hobj _ _ (by have := hv.2.1; simpa using this)
      (fun i hi => esAt_some hv.2 (by simpa using hi)) wq

/-! ## Memory -/

/-- The window's outer memory (`At2`'s): the stack below the frame. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 728) a

/-- The memory the window may change: the scratch stack and the message. -/
def W (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  scratch m0 S a ∨ InRange (reg m0 .rdi) 96 a

/-- Memory as at the entry outside `W`. -/
abbrev Mem (S : Nat) (m0 d : MachineData) : Prop := SameOutside m0.dmem d.dmem (W S m0)

/-- The nibbles' label. -/
abbrev nibL : Label := ".LCPI394_0"

section
variable {S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq} {values : Array E}
  {m0 : MachineData}

theorem stack_facts (hI : Inp S R fullPairs identity eq values index m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := ⟨hI.stack.1, hI.stack.2.1⟩

theorem rsp_sub (hI : Inp S R fullPairs identity eq values index m0) {k : Nat} (hk : k ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 k).toNat = (rspOf m0).toNat - k :=
  ProverAsm.Commit.X64.toNat_sub_ofNat (by have := hI.stack.1; omega)

theorem scratch_iff (hI : Inp S R fullPairs identity eq values index m0) {a : BitVec 64} :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have := stack_facts hI
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hI le_rfl]; omega), rsp_sub hI le_rfl]
  omega

theorem scratchRet_iff (hI : Inp S R fullPairs identity eq values index m0) {a : BitVec 64} :
    scratchRet m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have := stack_facts hI
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hI le_rfl]; omega), rsp_sub hI le_rfl]
  omega

theorem msg_iff (hI : Inp S R fullPairs identity eq values index m0) {a : BitVec 64} :
    InRange (reg m0 .rdi) 96 a ↔ (reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 96 :=
  inRange_iff hI.msgOff.1

theorem Out_iff (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {a : BitVec 64} :
    Out S m0 a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 728 := by
  have := stack_facts hI
  unfold Out
  rw [inRange_iff (by rw [rsp_sub hI le_rfl]; omega), rsp_sub hI le_rfl]
  omega

/-- The frame's bytes may change. -/
theorem frame_W (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) (a : BitVec 64)
    (h1 : (rspOf m0 - BitVec.ofNat 64 728).toNat ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0 - BitVec.ofNat 64 728).toNat + 728) : W S m0 a := by
  have := stack_facts hI
  rw [rsp_sub hI hS] at h1 h2
  exact .inl ((scratch_iff hI).mpr (by omega))

/-- The message is off the stack. -/
theorem msg_apart (hI : Inp S R fullPairs identity eq values index m0) :
    (reg m0 .rdi).toNat + 96 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat := by
  have h := hI.msgOff.2
  unfold Apart at h
  rw [rsp_sub hI le_rfl] at h
  have := stack_facts hI
  omega

/-- An object's byte: not in `W`, not outer memory. -/
theorem obj_byte (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {o : BitVec 64 × Nat}
    (ho : o ∈ objs m0 identity eq values) {i : Nat} (hi : i < o.2) :
    ¬W S m0 (off o.1 i) ∧ ¬Out S m0 (off o.1 i) := by
  obtain ⟨-, -, h⟩ := hI.obj o ho
  obtain ⟨h1, h2⟩ := h i hi
  have := stack_facts hI
  rw [scratchRet_iff hI] at h1
  refine ⟨fun hw => hw.elim (fun h => h1 (by rw [scratch_iff hI] at h; omega)) h2, fun hw => ?_⟩
  rw [Out_iff hI hS] at hw
  omega

/-- An object's bytes are the entry's while `Mem` holds. -/
theorem obj_get (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {d : MachineData}
    (hM : Mem S m0 d) {o : BitVec 64 × Nat} (ho : o ∈ objs m0 identity eq values) {i : Nat} (hi : i < o.2) :
    d.dmem.get? (off o.1 i) = m0.dmem.get? (off o.1 i) :=
  hM _ (obj_byte hI hS ho hi).1

theorem obj_word (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {d : MachineData}
    (hM : Mem S m0 d) {o : BitVec 64 × Nat} (ho : o ∈ objs m0 identity eq values) {j : Nat}
    (hj : j + 8 ≤ o.2) : word d.dmem (off o.1 j) = word m0.dmem (off o.1 j) := by
  obtain ⟨-, hm, -⟩ := hI.obj o ho
  refine word_of_bytes fun i hi => ?_
  rw [addr_add, obj_get hI hS hM ho (by omega), off, ← addr_add]
  exact get?_of_word (fun t ht => by rw [addr_add]; exact hm _ (by omega)) hi

/-- A word loaded from a cut's region inside an object is the entry's. -/
theorem load_obj (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {d : MachineData}
    (hM : Mem S m0 d) {env : Env} (h0 : env.mem0 = d.dmem) {o : BitVec 64 × Nat}
    (ho : o ∈ objs m0 identity eq values) {rr o' t : Nat} (ht : t + 8 ≤ o.2)
    (hb : env.base rr + BitVec.ofNat 64 o' = off o.1 t) :
    env.load rr o' 8 = word m0.dmem (off o.1 t) := by
  obtain ⟨-, hmo, -⟩ := hI.obj o ho
  have hm : Mapped env.mem0 (env.base rr + BitVec.ofNat 64 o') 8 := by
    rw [hb, h0]; intro i hi
    rw [off, addr_add, obj_get hI hS hM ho (by omega), off]
    exact hmo _ (by omega)
  rw [FoldWindow.load_word hm, h0, hb]
  exact obj_word hI hS hM ho ht

/-- An object's range: within the bytes `[o, o + len)` of an object. -/
theorem obj_sub (hI : Inp S R fullPairs identity eq values index m0) {o : BitVec 64 × Nat}
    (ho : o ∈ objs m0 identity eq values) {t len : Nat} (ht : t + len ≤ o.2) (hl : 0 < len) :
    Obj S m0 (off o.1 t) len := by
  obtain ⟨hnw, hm, h⟩ := hI.obj o ho
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; rw [off, toNat_add_ofNat _ _ (by omega)]; omega, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [off, addr_add]; exact hm _ (by omega)
  · have := h (t + i) (by omega); rwa [off, off, addr_add]

/-- The nibbles' table. -/
theorem nib_table (hI : Inp S R fullPairs identity eq values index m0) :
    TableAt m0 S (nibL, reduceNibbles ++ reduceNibbles) ∧
      RegionsApart [(lab nibL, 32)] [(reg m0 .rdi, 96)] := by
  obtain ⟨hts, hap⟩ := hI.rodata
  have ht : (nibL, reduceNibbles ++ reduceNibbles) ∈ productsRodata := by
    simp [productsRodata, gkrRodata, nibL]
  refine ⟨hts _ ht, fun p hp => hap p ?_⟩
  obtain ⟨x, hx, h⟩ := hp
  simp only [List.mem_singleton] at hx
  subst hx
  exact ⟨_, List.mem_map.mpr ⟨_, ht, rfl⟩, h⟩

omit [Kraken.Labels] in
/-- A range of an object is apart from a range of the stack's `S + 8` bytes and from the message. -/
theorem obj_apart {a : BitVec 64} {n : Nat}
    (ho : Obj S m0 a n) (hn : 0 < n) {b : BitVec 64} {n2 : Nat} (hn2 : 0 < n2)
    (hb : (∀ i < n2, scratchRet m0 S (b + BitVec.ofNat 64 i)) ∨
      ∀ i < n2, InRange (reg m0 .rdi) 96 (b + BitVec.ofNat 64 i)) :
    Apart a n b n2 := by
  by_contra hc
  obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hc
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, e⟩ := addr_of_range h3 h4
  have hx := ho.2.2 i hi
  rw [off, e] at hx
  rcases hb with hb | hb
  · exact hx.1 (hb j hj)
  · exact hx.2 (hb j hj)

/-- **A cut's regions from `p` on are new** when each is a range of an object, read-only, the cut's
other regions read-only but the frame and the message. -/
theorem fresh_obj [Host] (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {B : Cut2} {g : Nat → BitVec 64} {p : Nat} {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (hf : Fixed m0 728 g) (hB0 : B.rs[0]? = some (17, 736)) (hB1 : B.rs[1]? = some (5, 96))
    (hro : ∀ r < B.rs.length, p ≤ r → r ∈ B.ro)
    (hnro : ∀ r < B.rs.length, r ∉ B.ro → r = 0 ∨ r = 1) (hborn : B.born = [])
    (hobj : ∀ q ∈ B.rs.drop p, Obj S m0 (g q.1) q.2 ∧ 0 < q.2) :
    Fresh2 m0 d (Out S m0) B g p := by
  have len : ∀ {r b n}, (B.regions g)[r]? = some (b, n) → r < B.rs.length := fun {r b n} h => by
    rw [Cut.regions_get] at h
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  intro r hr b n hb
  have hrl := len hb
  rw [Cut.regions_get] at hb
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hmem : q ∈ B.rs.drop p := by
    rw [List.mem_iff_getElem?]
    exact ⟨r - p, by rw [List.getElem?_drop, Nat.add_sub_cancel' hr]; exact hq⟩
  obtain ⟨ho, hn⟩ := hobj q hmem
  have := stack_facts hI
  refine ⟨fun i hi => hk _ (ho.2.1 i hi), ho.1, fun r2 b2 n2 hne hb2 hro2 => ?_,
    fun _ i hi ho' => ?_, fun h => by rw [hborn] at h; cases h⟩
  · have hr2 : r2 ∉ B.ro := hro2.resolve_left fun h => h (hro r hrl hr)
    rcases hnro r2 (len hb2) hr2 with rfl | rfl
    · rw [Cut.regions_get, hB0] at hb2
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [hf.base_eq]
      have h728 := rsp_sub hI hS
      refine obj_apart ho hn (by decide) (.inl fun i hi => (scratchRet_iff hI).mpr ?_)
      rw [toNat_add_ofNat _ _ (by rw [h728]; omega), h728]; omega
    · rw [Cut.regions_get, hB1] at hb2
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      have e5 : g 5 = reg m0 .rdi := hf.regs .rdi
      rw [e5]
      have hnw := hI.msgOff.1
      unfold NoWrap at hnw
      exact obj_apart ho hn (by decide) (.inr fun i hi => (msg_iff hI).mpr
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
  · have hx := (ho.2.2 i hi).1
    rw [Out_iff hI hS] at ho'
    rw [scratchRet_iff hI, off] at hx
    omega

end

end

end ProverAsm.Bus.X64.Rms
