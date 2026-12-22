module

public import ProverAsm.Bus.X64.FoldWindow.Cuts
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.Coarsen.Facts
public import ProverAsm.Bus.X64.ProductsInto.Facts
public import ProverAsm.Bus.X64.Products.Defs

/-!
# `fold_scalar`'s window: what the entry gives

- `Reads.needed`: a byte that every memory agreeing with the entry's on `inputs` and holding the
  environment maps is one of `inputs`; so the objects the window reads (`objs`: the environment, the
  runs' `Vec` and buffer, the fold's environment, the rows' `Vec` and buffer, the challenge) are
  inputs, off the stack and apart from the output (`Inp.obj`);
- `Inp`: the entry state unpacked, the objects' words (`cA` … `qA`, the entry memory's words);
- the window's memory: the outer memory `Out` (the stack below the frame and the output), the
  memory it may change `W` (the scratch stack and the output).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64 (word_of_usizeAt bytes_of_usizeAt word_of_bytes)

@[expose] public section

/-! ## The objects -/

/-- The output's bytes: `4 n` scalars. -/
abbrev outN (n : Nat) : Nat := 24 * (4 * n)

/-- The environment's words, as the entry's memory holds them: the runs' `Vec` (`cA`), the fold's
environment (`fA`), the runs (`pA`), the rows' `Vec` (`vA`) and buffer (`qA`), the challenge
(`xA`). -/
def cA (m0 : MachineData) : BitVec 64 := word m0.dmem (reg m0 .rdi)
def fA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (reg m0 .rdi) 8)
def pA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (cA m0) 8)
def vA (m0 : MachineData) : BitVec 64 := word m0.dmem (fA m0)
def xA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (fA m0) 8)
def qA (m0 : MachineData) : BitVec 64 := word m0.dmem (off (vA m0) 8)

/-- The objects the window reads, address and size. -/
def objs (m0 : MachineData) (identity : List (Nat × Nat)) (values : Array E) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 16), (cA m0, 24), (pA m0, 16 * identity.length), (fA m0, 16), (vA m0, 24),
    (qA m0, 24 * values.size), (xA m0, 24)]

/-- An object the window reads: not wrapping, data memory, off the stack and the output. -/
def Obj (S n : Nat) (m0 : MachineData) (a : BitVec 64) (len : Nat) : Prop :=
  NoWrap a len ∧ Mapped m0.dmem a len ∧
    ∀ i < len, ¬scratchRet m0 S (off a i) ∧ ¬InRange (reg m0 .rdx) (outN n) (off a i)

end

/-! ## A byte the environment needs -/

public section

/-- **A byte the environment needs is an input**: one that every memory agreeing with `d` on
`inputs` and holding `P` maps. -/
theorem Reads.needed {inputs : BitVec 64 → Prop} {P : DataMem → Prop} {d : DataMem}
    (hR : Reads inputs P d) {a : BitVec 64}
    (h : ∀ d', (∀ p, inputs p → d'.get? p = d.get? p) → P d' → (d'.get? a).isSome) : inputs a := by
  classical
  by_contra ha
  have hag : ∀ p, inputs p → (d.erase a).get? p = d.get? p := fun p hp => by
    have : a ≠ p := by rintro rfl; exact ha hp
    simp [Std.ExtHashMap.getElem?_erase, this]
  have := h _ hag (hR _ hag)
  simp [Std.ExtHashMap.get?_eq_getElem?] at this

/-- Two `usize`s at the same bytes are equal. -/
theorem usize_eq {d d' : DataMem} {a : BitVec 64} {x x' : Nat} (h : UsizeAt d a x) (h' : UsizeAt d' a x')
    (he : ∀ i < 8, d'.get? (off a i) = d.get? (off a i)) : x = x' := by
  have e1 : word d' a = BitVec.ofNat 64 x :=
    word_of_bytes fun i hi => (he i hi).trans (bytes_of_usizeAt h i hi)
  have e2 := word_of_usizeAt h'
  rw [e1] at e2
  have := congrArg BitVec.toNat e2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] at this
  exact this

/-- Two pointers at the same bytes are equal. -/
theorem ptr_eq {d d' : DataMem} {a b b' : BitVec 64} (h : PtrAt d a b) (h' : PtrAt d' a b')
    (he : ∀ i < 8, d'.get? (off a i) = d.get? (off a i)) : b = b' :=
  BitVec.eq_of_toNat_eq (usize_eq h h' he)

/-- A pointer is the word there. -/
theorem ptr_word {d : DataMem} {a b : BitVec 64} (h : PtrAt d a b) : word d a = b := by
  rw [word_of_usizeAt h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem usize_some {d : DataMem} {a : BitVec 64} {x : Nat} (h : UsizeAt d a x) {i : Nat} (hi : i < 8) :
    (d.get? (off a i)).isSome := by
  rw [bytes_of_usizeAt h i hi]; rfl

theorem vec_some {d : DataMem} {a p : BitVec 64} {len : Nat} (h : VecAt d a p len) {i : Nat} (hi : i < 24) :
    (d.get? (off a i)).isSome := by
  obtain ⟨cap, h0, h8, h16, -⟩ := h
  have e : ∀ o, off a (o + i % 8) = off (off a o) (i % 8) := fun o => (addr_add a o (i % 8)).symm
  rcases (show i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 by omega) with h | h | h
  · have := usize_some h0 (i := i % 8) (by omega); rwa [show i % 8 = i by omega] at this
  · have := usize_some h8 (i := i % 8) (by omega); rwa [← e, show 8 + i % 8 = i by omega] at this
  · have := usize_some h16 (i := i % 8) (by omega); rwa [← e, show 16 + i % 8 = i by omega] at this

theorem vec_eq {d d' : DataMem} {a p p' : BitVec 64} {len len' : Nat} (h : VecAt d a p len)
    (h' : VecAt d' a p' len') (he : ∀ i < 24, d'.get? (off a i) = d.get? (off a i)) :
    p = p' ∧ len = len' := by
  obtain ⟨-, -, h8, h16, -⟩ := h
  obtain ⟨-, -, h8', h16', -⟩ := h'
  have e : ∀ o i, off (off a o) i = off a (o + i) := fun o i => addr_add a o i
  exact ⟨BitVec.eq_of_toNat_eq (usize_eq h8 h8' fun i hi => by rw [e]; exact he _ (by omega)),
    usize_eq h16 h16' fun i hi => by rw [e]; exact he _ (by omega)⟩

theorem bytes_some {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {i : Nat}
    (hi : i < bs.length) : (d.get? (off a i)).isSome := by
  rw [h i hi]; rfl

end

/-! ## The entry state -/

@[expose] public section
variable [Kraken.Labels] {S : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base n : Nat}
  {inputs : BitVec 64 → Prop} {m0 : MachineData}

omit [Kraken.Labels] in
/-- The environment's facts in `d`, the words its own. -/
theorem envAt_parts {d : DataMem} {e : BitVec 64} (h : FoldWindowEnvAt d e identity values r) :
    ∃ c f v x p q, PtrAt d e c ∧ PtrAt d (off e 8) f ∧ PtrAt d f v ∧ PtrAt d (off f 8) x ∧
      VecAt d c p identity.length ∧ RangesAt d p identity ∧ VecAt d v q values.size ∧
      EsAt d q values.toList ∧ BytesAt d x r.toBytes ∧ NoWrap e 16 ∧ NoWrap c 24 ∧ NoWrap f 16 ∧
      NoWrap v 24 ∧ NoWrap x 24 := by
  obtain ⟨c, f, v, x, h1, h2, h3, h4, ⟨p, hv, hr⟩, ⟨q, hq, hes⟩, hx, n1, n2, n3, n4, n5⟩ := h
  exact ⟨c, f, v, x, p, q, h1, h2, h3, h4, hv, hr, by simpa using hq, hes, hx, n1, n2, n3, n4, n5⟩

/-- **The entry state, unpacked.** -/
structure Inp (S : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E) (base n : Nat)
    (m0 : MachineData) : Prop where
  df : m0.df = false
  stack : StackOk m0 S
  rsp8 : (rspOf m0).toNat % 16 = 8
  rodata : RodataPre S productsRodata [(reg m0 .rdx, outN n)] m0
  got : GotAt m0 S [(reg m0 .rdx, outN n)] ["memcpy", "memset"]
  outMap : Mapped m0.dmem (reg m0 .rdx) (outN n)
  outOff : OffStack m0 S (reg m0 .rdx) (outN n)
  rsi : (reg m0 .rsi).toNat = base
  cnt : (reg m0 .rcx).toNat = 4 * n
  rows : 2 * (base + n) ≤ values.size / 4
  size : 24 * values.size < 2 ^ 63
  sorted : Sorted identity
  align : (reg m0 .rdx).toNat % 8 = 0
  envC : PtrAt m0.dmem (reg m0 .rdi) (cA m0)
  envF : PtrAt m0.dmem (off (reg m0 .rdi) 8) (fA m0)
  runsV : VecAt m0.dmem (cA m0) (pA m0) identity.length
  runs : RangesAt m0.dmem (pA m0) identity
  rowsP : PtrAt m0.dmem (fA m0) (vA m0)
  chalP : PtrAt m0.dmem (off (fA m0) 8) (xA m0)
  rowsV : VecAt m0.dmem (vA m0) (qA m0) values.size
  rowsE : EsAt m0.dmem (qA m0) values.toList
  chal : BytesAt m0.dmem (xA m0) r.toBytes
  obj : ∀ o ∈ objs m0 identity values, Obj S n m0 o.1 o.2

theorem pre_inp (hpre : FoldWindowPre S identity values r base n inputs m0) :
    Inp S identity values r base n m0 := by
  obtain ⟨⟨hdf, hst, h16, hro, hgot, hR, hout, -, hin⟩, hb, hc, hrows, hsz, hs, hal⟩ := hpre
  obtain ⟨hmap, hoff⟩ := hout _ (List.mem_singleton_self _)
  have hE := hR _ fun _ _ => rfl
  obtain ⟨c, f, v, x, p, q, e1, e2, e3, e4, hv, hr, hrv, hes, hx, n1, n2, n3, n4, n5⟩ := envAt_parts hE
  have ec : cA m0 = c := ptr_word e1
  have ef : fA m0 = f := ptr_word e2
  have ev : vA m0 = v := by rw [vA, ef]; exact ptr_word e3
  have ex : xA m0 = x := by rw [xA, ef]; exact ptr_word e4
  have ep : pA m0 = p := by
    obtain ⟨_, -, h8, -⟩ := hv; rw [pA, ec]; exact ptr_word h8
  have eq : qA m0 = q := by
    obtain ⟨_, -, h8, -⟩ := hrv; rw [qA, ev]; exact ptr_word h8
  -- the objects' bytes are inputs, in the order the environment reaches them
  have i1 : ∀ i < 16, inputs (off (reg m0 .rdi) i) := fun i hi => Reads.needed hR fun d' _ hP => by
    obtain ⟨_, _, _, _, _, _, e1', e2', -⟩ := envAt_parts hP
    rcases Nat.lt_or_ge i 8 with h | h
    · exact usize_some e1' h
    · have := usize_some e2' (i := i - 8) (by omega)
      rwa [off, off, addr_add, show 8 + (i - 8) = i by omega] at this
  have i2 : ∀ i < 24, inputs (off c i) ∧ (i < 16 → inputs (off f i)) := fun i hi => by
    refine ⟨Reads.needed hR fun d' hag hP => ?_, fun hi16 => Reads.needed hR fun d' hag hP => ?_⟩
    · obtain ⟨c', _, _, _, _, _, e1', _, _, _, hv', -⟩ := envAt_parts hP
      rw [ptr_eq e1 e1' fun i hi => hag _ (i1 i (by omega))]
      exact vec_some hv' hi
    · obtain ⟨_, f', _, _, _, _, _, e2', e3', e4', -⟩ := envAt_parts hP
      rw [ptr_eq e2 e2' fun i hi => by simp only [off, addr_add]; exact hag _ (i1 (8 + i) (by omega))]
      rcases Nat.lt_or_ge i 8 with h | h
      · exact usize_some e3' h
      · have := usize_some e4' (i := i - 8) (by omega)
        rwa [off, off, addr_add, show 8 + (i - 8) = i by omega] at this
  -- the memories that agree on the inputs found so far hold the same words
  have dec : ∀ d', (∀ p, inputs p → d'.get? p = m0.dmem.get? p) →
      FoldWindowEnvAt d' (reg m0 .rdi) identity values r →
      RangesAt d' p identity ∧ BytesAt d' x r.toBytes ∧ ∃ q', VecAt d' v q' values.size ∧
        EsAt d' q' values.toList := by
    intro d' hag hP
    obtain ⟨c', f', v', x', p', q', e1', e2', e3', e4', hv', hr', hrv', hes', hx', -⟩ := envAt_parts hP
    have hc : c = c' := ptr_eq e1 e1' fun i hi => hag _ (i1 i (by omega))
    have hf : f = f' := ptr_eq e2 e2' fun i hi => by simp only [off, addr_add]; exact hag _ (i1 (8 + i) (by omega))
    subst hc hf
    have hp : p = p' := (vec_eq hv hv' fun i hi => hag _ (i2 i hi).1).1
    have hvv : v = v' := ptr_eq e3 e3' fun i hi => hag _ ((i2 i (by omega)).2 (by omega))
    have hxx : x = x' := ptr_eq e4 e4' fun i hi => by
      simp only [off, addr_add]; exact hag _ ((i2 (8 + i) (by omega)).2 (by omega))
    subst hp hvv hxx
    exact ⟨hr', hx', q', hrv', hes'⟩
  have i3 : ∀ i, (i < 16 * identity.length → inputs (off p i)) ∧ (i < 24 → inputs (off v i)) ∧
      (i < 24 → inputs (off x i)) := fun i => by
    refine ⟨fun hi => Reads.needed hR fun d' hag hP => ?_, fun hi => Reads.needed hR fun d' hag hP => ?_,
      fun hi => Reads.needed hR fun d' hag hP => ?_⟩
    · exact Coarsen.ranges_mapped (dec d' hag hP).1 i hi
    · obtain ⟨q', hq', -⟩ := (dec d' hag hP).2.2
      exact vec_some hq' hi
    · exact bytes_some (dec d' hag hP).2.1 (by rw [ProductsInto.E.toBytes_length]; exact hi)
  have i4 : ∀ i < 24 * values.size, inputs (off q i) := fun i hi => Reads.needed hR fun d' hag hP => by
    obtain ⟨q', hq', hes'⟩ := (dec d' hag hP).2.2
    rw [(vec_eq hrv hq' fun i hi => hag _ ((i3 i).2.1 hi)).1]
    exact bytes_some hes'.2 (by
      rw [ProductsInto.flatMap_length_uniform _ ProductsInto.E.toBytes_length, Array.length_toList]; exact hi)
  have hobj : ∀ a len, NoWrap a len → (∀ i < len, (m0.dmem.get? (off a i)).isSome) →
      (∀ i < len, inputs (off a i)) → Obj S n m0 a len := fun a len hnw hm hi =>
    ⟨hnw, hm, fun i h => ⟨(hin _ (hi i h)).1, fun h' => (hin _ (hi i h)).2 ⟨_, List.mem_singleton_self _, h'⟩⟩⟩
  refine ⟨hdf, hst, h16, hro, hgot, hmap, hoff, hb, hc, hrows, hsz, hs, hal, ec ▸ e1, ef ▸ e2,
    ec ▸ ep ▸ hv, ep ▸ hr, ef ▸ ev ▸ e3, ef ▸ ex ▸ e4, ev ▸ eq ▸ hrv, eq ▸ hes, ex ▸ hx, ?_⟩
  simp only [objs, List.mem_cons, List.not_mem_nil, or_false]
  rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact hobj _ _ n1 (fun i hi => by
      rcases Nat.lt_or_ge i 8 with h | h
      · exact usize_some e1 h
      · have := usize_some e2 (i := i - 8) (by omega)
        rwa [off, off, addr_add, show 8 + (i - 8) = i by omega] at this) i1
  · rw [ec]; exact hobj _ _ n2 (fun i hi => vec_some hv hi) fun i hi => (i2 i hi).1
  · rw [ep]; exact hobj _ _ (show NoWrap _ _ ∧ _ from hr).1 (fun i hi => Coarsen.ranges_mapped hr i hi) fun i hi => (i3 i).1 hi
  · rw [ef]; exact hobj _ _ n3 (fun i hi => by
      rcases Nat.lt_or_ge i 8 with h | h
      · exact usize_some e3 h
      · have := usize_some e4 (i := i - 8) (by omega)
        rwa [off, off, addr_add, show 8 + (i - 8) = i by omega] at this)
      fun i hi => (i2 i (by omega)).2 hi
  · rw [ev]; exact hobj _ _ n4 (fun i hi => vec_some hrv hi) fun i hi => (i3 i).2.1 hi
  · rw [eq]
    have hl : (values.toList.flatMap E.toBytes).length = 24 * values.size := by
      rw [ProductsInto.flatMap_length_uniform _ ProductsInto.E.toBytes_length, Array.length_toList]
    obtain ⟨hnw, hby⟩ := hes
    exact hobj _ _ (by rwa [Array.length_toList] at hnw) (fun i hi => bytes_some hby (by rw [hl]; exact hi)) i4
  · rw [ex]; exact hobj _ _ n5 (fun i hi => bytes_some hx (by rw [ProductsInto.E.toBytes_length]; exact hi))
      fun i hi => (i3 i).2.2 hi

/-! ## Memory -/

/-- A label's address. -/
abbrev lab (l : Label) : BitVec 64 := (Kraken.label! l).toBitVec

/-- The window's outer memory (`At2`'s): the stack below the frame and the output. -/
def Out (S n : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 440) a ∨ InRange (reg m0 .rdx) (outN n) a

/-- The memory the window may change: the scratch stack and the output. -/
def W (S n : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  scratch m0 S a ∨ InRange (reg m0 .rdx) (outN n) a

/-- Memory as at the entry outside `W`. -/
def Mem (S n : Nat) (m0 d : MachineData) : Prop := SameOutside m0.dmem d.dmem (W S n m0)

/-- No heap part: what the window writes outside its frame is outer memory. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- What every cut from `c0` on carries: the direction flag clear, `Mem`, the label regions' bases at
ghosts 18 to 22, the runs' `Vec` and the fold's environment at ghosts 23 and 24, the callees' return
slot 8 below the frame. -/
structure Bs (S n : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  mem : Mem S n m0 d
  lb : ∀ j < 5, g (18 + j) = lab (labs.getD j default).1
  c : g 23 = cA m0
  f : g 24 = fA m0
  ret : g 27 = g 17 - BitVec.ofNat 64 8

theorem stack_facts (hI : Inp S identity values r base n m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := ⟨hI.stack.1, hI.stack.2.1⟩

theorem rsp_sub (hI : Inp S identity values r base n m0) {k : Nat} (hk : k ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 k).toNat = (rspOf m0).toNat - k :=
  ProverAsm.Commit.X64.toNat_sub_ofNat (by have := hI.stack.1; omega)

theorem scratch_iff (hI : Inp S identity values r base n m0) {a : BitVec 64} :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have := stack_facts hI
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hI le_rfl]; omega), rsp_sub hI le_rfl]
  omega

theorem scratchRet_iff (hI : Inp S identity values r base n m0) {a : BitVec 64} :
    scratchRet m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have := stack_facts hI
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hI le_rfl]; omega), rsp_sub hI le_rfl]
  omega

theorem out_iff (hI : Inp S identity values r base n m0) {a : BitVec 64} :
    InRange (reg m0 .rdx) (outN n) a ↔
      (reg m0 .rdx).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdx).toNat + outN n :=
  inRange_iff hI.outOff.1

theorem Out_iff (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {a : BitVec 64} :
    Out S n m0 a ↔ ((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 440) ∨
      InRange (reg m0 .rdx) (outN n) a := by
  have := stack_facts hI
  unfold Out
  rw [inRange_iff (by rw [rsp_sub hI le_rfl]; omega), rsp_sub hI le_rfl]
  constructor
  · rintro (h | h)
    · exact .inl (by omega)
    · exact .inr h
  · rintro (h | h)
    · exact .inl (by omega)
    · exact .inr h

/-- The output is off the stack. -/
theorem out_apart (hI : Inp S identity values r base n m0) :
    (reg m0 .rdx).toNat + outN n ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rdx).toNat := by
  have h := hI.outOff.2
  unfold Apart at h
  rw [rsp_sub hI le_rfl] at h
  have := stack_facts hI
  omega

/-- An object's byte: not in `W`, not outer memory. -/
theorem obj_byte (hI : Inp S identity values r base n m0) {o : BitVec 64 × Nat} (ho : o ∈ objs m0 identity values)
    {i : Nat} (hi : i < o.2) : ¬W S n m0 (off o.1 i) ∧ ¬Out S n m0 (off o.1 i) := by
  obtain ⟨-, -, h⟩ := hI.obj o ho
  obtain ⟨h1, h2⟩ := h i hi
  have := stack_facts hI
  rw [scratchRet_iff hI] at h1
  refine ⟨fun hw => hw.elim (fun h => h1 (by rw [scratch_iff hI] at h; omega)) h2, fun hw => ?_⟩
  unfold Out at hw
  rcases hw with hw | hw
  · rw [inRange_iff (by rw [rsp_sub hI le_rfl]; omega), rsp_sub hI le_rfl] at hw; omega
  · exact h2 hw

/-- An object's words are the entry's while `Mem` holds. -/
theorem obj_get (hI : Inp S identity values r base n m0) {d : MachineData} (hM : Mem S n m0 d)
    {o : BitVec 64 × Nat} (ho : o ∈ objs m0 identity values) {i : Nat} (hi : i < o.2) :
    d.dmem.get? (off o.1 i) = m0.dmem.get? (off o.1 i) :=
  hM _ (obj_byte hI ho hi).1

theorem obj_word (hI : Inp S identity values r base n m0) {d : MachineData} (hM : Mem S n m0 d)
    {o : BitVec 64 × Nat} (ho : o ∈ objs m0 identity values) {j : Nat} (hj : j + 8 ≤ o.2) :
    word d.dmem (off o.1 j) = word m0.dmem (off o.1 j) := by
  obtain ⟨-, hm, -⟩ := hI.obj o ho
  refine word_of_bytes fun i hi => ?_
  rw [addr_add, obj_get hI hM ho (by omega), off, ← addr_add]
  exact get?_of_word (fun t ht => by rw [addr_add]; exact hm _ (by omega)) hi

/-! ## Regions by kind

Every region of a cut lies in the stack, in an object the window reads, in a label region, or in
the output; two regions of different kinds are apart unless both are read-only data (an object or a
label region), which may overlap. -/

/-- The label regions: `memcpy`'s GOT slot, the four constants. -/
def labRegs : List (BitVec 64 × Nat) :=
  [(gotAddr "memcpy", 8), (lab ".LCPI398_0", 32), (lab ".LCPI398_1", 32), (lab ".LCPI398_2", 32),
    (lab ".LCPI398_3", 32)]

/-- The constants' tables. -/
def cTabs : List (Label × List UInt8) :=
  [(".LCPI398_0", wordsLE [0, 1, 0, 0]), (".LCPI398_1", wordsLE [0, 0, 1, 0]),
    (".LCPI398_2", wordsLE [1, 0, 0, 1]), (".LCPI398_3", reduceNibbles ++ reduceNibbles)]

omit [Kraken.Labels] in
theorem cTabs_sub : ∀ t ∈ cTabs, t ∈ productsRodata := by decide

theorem table_at (hI : Inp S identity values r base n m0) {t : Label × List UInt8} (ht : t ∈ cTabs) :
    TableAt m0 S t ∧ RegionsApart [(lab t.1, t.2.length)] [(reg m0 .rdx, outN n)] := by
  obtain ⟨hts, hap⟩ := hI.rodata
  refine ⟨hts t (cTabs_sub t ht), fun p hp => hap p ?_⟩
  obtain ⟨x, hx, h⟩ := hp
  simp only [List.mem_singleton] at hx
  subst hx
  exact ⟨_, List.mem_map.mpr ⟨t, cTabs_sub t ht, rfl⟩, h⟩

/-- A table's region: not wrapping, data memory, apart from the stack, no byte of it the output's. -/
theorem tab_facts (hI : Inp S identity values r base n m0) {t : Label × List UInt8} (ht : t ∈ cTabs) :
    NoWrap (lab t.1) t.2.length ∧ Mapped m0.dmem (lab t.1) t.2.length ∧
      Apart (lab t.1) t.2.length (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      ∀ a, InRange (lab t.1) t.2.length a → ¬InRange (reg m0 .rdx) (outN n) a := by
  obtain ⟨⟨-, ⟨hm, hnw, hap⟩, -⟩, hra⟩ := table_at hI ht
  exact ⟨hnw, hm, hap, fun a h1 h2 => hra a ⟨_, List.mem_singleton_self _, h1⟩ ⟨_, List.mem_singleton_self _, h2⟩⟩

/-- A label region: not wrapping, data memory, apart from the stack, no byte of it the output's. -/
theorem lab_facts (hI : Inp S identity values r base n m0) {x : BitVec 64 × Nat} (hx : x ∈ labRegs) :
    NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      ∀ a, InRange x.1 x.2 a → ¬InRange (reg m0 .rdx) (outN n) a := by
  simp only [labRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨-, hnw, hap, har⟩ := hI.got.1 "memcpy" (by simp)
    have h := har _ (List.mem_singleton_self _)
    refine ⟨hnw, GotAt.mapped hI.got (by simp), hap, fun a h1 h2 => ?_⟩
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at h1
    rw [out_iff hI] at h2
    unfold Apart at h
    simp only at h h1
    omega
  · have := tab_facts hI (t := (".LCPI398_0", wordsLE [0, 1, 0, 0])) (by simp [cTabs])
    rwa [show (wordsLE [0, 1, 0, 0]).length = 32 by decide] at this
  · have := tab_facts hI (t := (".LCPI398_1", wordsLE [0, 0, 1, 0])) (by simp [cTabs])
    rwa [show (wordsLE [0, 0, 1, 0]).length = 32 by decide] at this
  · have := tab_facts hI (t := (".LCPI398_2", wordsLE [1, 0, 0, 1])) (by simp [cTabs])
    rwa [show (wordsLE [1, 0, 0, 1]).length = 32 by decide] at this
  · have := tab_facts hI (t := (".LCPI398_3", reduceNibbles ++ reduceNibbles)) (by simp [cTabs])
    rwa [show (reduceNibbles ++ reduceNibbles).length = 32 by decide] at this

/-- An object's bytes are off the stack and the output. -/
theorem obj_bytes (hI : Inp S identity values r base n m0) {o : BitVec 64 × Nat} (ho : o ∈ objs m0 identity values)
    {a : BitVec 64} (h1 : o.1.toNat ≤ a.toNat) (h2 : a.toNat < o.1.toNat + o.2) :
    ¬scratchRet m0 S a ∧ ¬InRange (reg m0 .rdx) (outN n) a := by
  obtain ⟨-, -, h⟩ := hI.obj o ho
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact h i hi

/-- A region's kind: the frame (with the return address), the stack below it, an object the window
reads, a label region, the output. -/
inductive Kd | frm | blw | obj | lab | out
  deriving DecidableEq

/-- The range `[b, b + len)` lies in a region of kind `k`. -/
def InK (S n : Nat) (m0 : MachineData) (identity : List (Nat × Nat)) (values : Array E) :
    Kd → BitVec 64 → Nat → Prop
  | .frm, b, len => (rspOf m0).toNat - 440 ≤ b.toNat ∧ b.toNat + len ≤ (rspOf m0).toNat + 8
  | .blw, b, len => (rspOf m0).toNat - S ≤ b.toNat ∧ b.toNat + len ≤ (rspOf m0).toNat - 440
  | .obj, b, len => ∃ o ∈ objs m0 identity values, o.1.toNat ≤ b.toNat ∧ b.toNat + len ≤ o.1.toNat + o.2
  | .lab, b, len => ∃ x ∈ labRegs, x.1.toNat ≤ b.toNat ∧ b.toNat + len ≤ x.1.toNat + x.2
  | .out, b, len => (reg m0 .rdx).toNat ≤ b.toNat ∧ b.toNat + len ≤ (reg m0 .rdx).toNat + outN n

/-- Two kinds whose regions are apart, in one order. -/
def Kd.apart1 : Kd → Kd → Bool
  | .frm, .blw | .frm, .obj | .frm, .lab | .frm, .out | .blw, .obj | .blw, .lab | .blw, .out
  | .obj, .out | .lab, .out => true
  | _, _ => false

/-- Two kinds whose regions are apart: any two but two of read-only data, or of the same kind. -/
def Kd.apart (k k' : Kd) : Bool := k.apart1 k' || k'.apart1 k

/-- The kinds of outer memory. -/
def Kd.outer : Kd → Bool
  | .blw | .out => true
  | _ => false

/-- A byte of a region of kind `k`. -/
def KB (S n : Nat) (m0 : MachineData) (identity : List (Nat × Nat)) (values : Array E) :
    Kd → BitVec 64 → Prop
  | .frm, a => (rspOf m0).toNat - 440 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8
  | .blw, a => (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 440
  | .obj, a => ∃ o ∈ objs m0 identity values, o.1.toNat ≤ a.toNat ∧ a.toNat < o.1.toNat + o.2
  | .lab, a => ∃ x ∈ labRegs, x.1.toNat ≤ a.toNat ∧ a.toNat < x.1.toNat + x.2
  | .out, a => (reg m0 .rdx).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdx).toNat + outN n

theorem kb_of {k : Kd} {b a : BitVec 64} {len : Nat} (h : InK S n m0 identity values k b len)
    (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + len) : KB S n m0 identity values k a := by
  cases k
  · exact ⟨by simp only [InK] at h; omega, by simp only [InK] at h; omega⟩
  · exact ⟨by simp only [InK] at h; omega, by simp only [InK] at h; omega⟩
  · obtain ⟨o, ho, h3, h4⟩ := h; exact ⟨o, ho, by omega, by omega⟩
  · obtain ⟨x, hx, h3, h4⟩ := h; exact ⟨x, hx, by omega, by omega⟩
  · exact ⟨by simp only [InK] at h; omega, by simp only [InK] at h; omega⟩

/-- No byte is in two regions of kinds that are apart. -/
theorem kb_disj1 (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {k1 k2 : Kd} (hk : k1.apart1 k2 = true)
    {a : BitVec 64} (h1 : KB S n m0 identity values k1 a) (h2 : KB S n m0 identity values k2 a) : False := by
  have := stack_facts hI
  have hs := rsp_sub hI (k := S) le_rfl
  have so : ∀ {a : BitVec 64}, (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 →
      ¬KB S n m0 identity values .obj a := fun h h' ⟨o, ho, h3, h4⟩ =>
    (obj_bytes hI ho h3 h4).1 ((scratchRet_iff hI).mpr ⟨h, h'⟩)
  have sl : ∀ {a : BitVec 64}, (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 →
      ¬KB S n m0 identity values .lab a := fun h h' ⟨x, hx, h3, h4⟩ => by
    have := (lab_facts hI hx).2.2.1
    unfold Apart at this; rw [hs] at this; omega
  have st : ∀ {a : BitVec 64}, (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 →
      ¬KB S n m0 identity values .out a := fun h h' h'' => by
    have := out_apart hI
    simp only [KB] at h''; omega
  match k1, k2, hk, h1, h2 with
  | .frm, .blw, _, h1, h2 => simp only [KB] at h1 h2; omega
  | .frm, .obj, _, h1, h2 => simp only [KB] at h1; exact so (by omega) (by omega) h2
  | .frm, .lab, _, h1, h2 => simp only [KB] at h1; exact sl (by omega) (by omega) h2
  | .frm, .out, _, h1, h2 => simp only [KB] at h1; exact st (by omega) (by omega) h2
  | .blw, .obj, _, h1, h2 => simp only [KB] at h1; exact so (by omega) (by omega) h2
  | .blw, .lab, _, h1, h2 => simp only [KB] at h1; exact sl (by omega) (by omega) h2
  | .blw, .out, _, h1, h2 => simp only [KB] at h1; exact st (by omega) (by omega) h2
  | .obj, .out, _, ⟨o, ho, h3, h4⟩, h2 => exact (obj_bytes hI ho h3 h4).2 ((out_iff hI).mpr h2)
  | .lab, .out, _, ⟨x, hx, h3, h4⟩, h2 =>
    have hf := lab_facts hI hx
    exact hf.2.2.2 a ((inRange_iff hf.1).mpr ⟨h3, h4⟩) ((out_iff hI).mpr h2)

theorem kb_disj (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {k1 k2 : Kd} (hk : k1.apart k2 = true)
    {a : BitVec 64} (h1 : KB S n m0 identity values k1 a) (h2 : KB S n m0 identity values k2 a) : False := by
  rcases Bool.or_eq_true_iff.mp hk with h | h
  · exact kb_disj1 hI hS h h1 h2
  · exact kb_disj1 hI hS h h2 h1

/-- **Regions of kinds that are apart are apart.** -/
theorem kd_apart (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {k1 k2 : Kd} (hk : k1.apart k2 = true)
    {b1 b2 : BitVec 64} {n1 n2 : Nat} (hn1 : 0 < n1) (hn2 : 0 < n2) (h1 : InK S n m0 identity values k1 b1 n1)
    (h2 : InK S n m0 identity values k2 b2 n2) : Apart b1 n1 b2 n2 := by
  by_contra hc
  obtain ⟨a, ha1, ha2⟩ := common_of_not_apart hn1 hn2 hc
  exact kb_disj hI hS hk (kb_of h1 ha1.1 ha1.2) (kb_of h2 ha2.1 ha2.2)

/-- **A byte is outer memory exactly in the regions of an outer kind.** -/
theorem kb_out (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {k : Kd} {a : BitVec 64}
    (h : KB S n m0 identity values k a) : Out S n m0 a ↔ k.outer = true := by
  have := stack_facts hI
  rw [Out_iff hI hS, out_iff hI]
  have nb : KB S n m0 identity values k a → k.outer = false →
      ¬(((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 440) ∨
        ((reg m0 .rdx).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdx).toNat + outN n)) := fun h ho hh => by
    rcases hh with hh | hh
    · exact kb_disj hI hS (k2 := .blw) (by cases k <;> simp_all [Kd.outer, Kd.apart, Kd.apart1]) h hh
    · exact kb_disj hI hS (k2 := .out) (by cases k <;> simp_all [Kd.outer, Kd.apart, Kd.apart1]) h hh
  cases k
  · exact ⟨fun hh => absurd hh (nb h rfl), fun hh => by cases hh⟩
  · exact ⟨fun _ => rfl, fun _ => .inl h⟩
  · exact ⟨fun hh => absurd hh (nb h rfl), fun hh => by cases hh⟩
  · exact ⟨fun hh => absurd hh (nb h rfl), fun hh => by cases hh⟩
  · exact ⟨fun _ => rfl, fun _ => .inr h⟩

/-- A region of a kind does not wrap and is data memory at the entry. -/
theorem inK_facts (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {k : Kd} {b : BitVec 64} {len : Nat}
    (h : InK S n m0 identity values k b len) : NoWrap b len ∧ Mapped m0.dmem b len := by
  have := stack_facts hI
  have hs := rsp_sub hI (k := S) le_rfl
  have hstk : (rspOf m0).toNat - S ≤ b.toNat → b.toNat + len ≤ (rspOf m0).toNat + 8 →
      NoWrap b len ∧ Mapped m0.dmem b len := fun h1 h2 => by
    refine ⟨by unfold NoWrap; omega, fun i hi => ?_⟩
    have hm := hI.stack.2.2 (b.toNat + i - ((rspOf m0).toNat - S)) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (b.toNat + i - ((rspOf m0).toNat - S)) =
      b + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hs]; omega)] at hm
  have hsub : ∀ {c : BitVec 64} {m : Nat}, NoWrap c m → Mapped m0.dmem c m → c.toNat ≤ b.toNat →
      b.toNat + len ≤ c.toNat + m → NoWrap b len ∧ Mapped m0.dmem b len := fun {c m} hn hm h1 h2 => by
    unfold NoWrap at hn
    refine ⟨by unfold NoWrap; omega, fun i hi => ?_⟩
    have := hm (b.toNat - c.toNat + i) (by omega)
    rwa [show c + BitVec.ofNat 64 (b.toNat - c.toNat + i) = b + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at this
  cases k
  · exact hstk (by simp only [InK] at h; omega) (by simp only [InK] at h; omega)
  · exact hstk (by simp only [InK] at h; omega) (by simp only [InK] at h; omega)
  · obtain ⟨o, ho, h3, h4⟩ := h
    obtain ⟨hn, hm, -⟩ := hI.obj o ho
    exact hsub hn hm h3 h4
  · obtain ⟨x, hx, h3, h4⟩ := h
    obtain ⟨hn, hm, -⟩ := lab_facts hI hx
    exact hsub hn hm h3 h4
  · simp only [InK] at h
    exact hsub hI.outOff.1 hI.outMap h.1 h.2

/-- **An environment is well formed** when its regions are of kinds `ks`, two not both read-only
of kinds that are apart. -/
theorem wf_by (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {env : Env} {d : DataMem}
    (h0 : env.mem0 = d) (hk : Kept m0.dmem d) (ks : List Kd)
    (hreg : ∀ j b len, env.regions[j]? = some (b, len) → InK S n m0 identity values (ks.getD j .frm) b len ∧ 0 < len)
    (hpair : ∀ j j2 b b2 len len2, env.regions[j]? = some (b, len) → env.regions[j2]? = some (b2, len2) →
      j ∉ env.roRegions → j ≠ j2 → (ks.getD j .frm).apart (ks.getD j2 .frm) = true) : env.WFRo := by
  refine ⟨fun j b len h => ?_, fun j b len h i hi => ?_, fun j j2 b b2 len len2 hro hne h h2 => ?_⟩
  · have := (inK_facts hI hS (hreg j b len h).1).1; exact this
  · rw [h0]; exact hk _ ((inK_facts hI hS (hreg j b len h).1).2 i hi)
  · exact kd_apart hI hS (hpair j j2 b b2 len len2 h h2 hro hne) (hreg j b len h).2 (hreg j2 b2 len2 h2).2
      (hreg j b len h).1 (hreg j2 b2 len2 h2).1

/-- The kinds `ks` of a cut's regions agree with its read-only and born ones from `p` on: two
regions not both read-only are of kinds that are apart, a region is born exactly when it is of an
outer kind. -/
def kindsOk (B : Cut2) (ks : List Kd) (p : Nat) : Bool :=
  ks.length == B.rs.length &&
  (List.range ks.length).all fun r => decide (r < p) ||
    ((List.range ks.length).all (fun r2 => r2 == r || (B.ro.contains r && B.ro.contains r2) ||
      (ks.getD r .frm).apart (ks.getD r2 .frm)) &&
    (B.born.contains r == (ks.getD r .frm).outer))

/-- **A cut's regions from `p` on are new**, given each region's kind. -/
theorem fresh_by (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} {d : MachineData} (hk : Kept m0.dmem d.dmem) (ks : List Kd) (hok : kindsOk B ks p = true)
    (hreg : ∀ r b len, (B.regions g')[r]? = some (b, len) → InK S n m0 identity values (ks.getD r .frm) b len ∧ 0 < len) :
    Fresh2 m0 d (Out S n m0) B g' p := by
  unfold kindsOk at hok
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlen, hall'⟩ := hok
  have hall : ∀ r < ks.length, r < p ∨ ((∀ r2 < ks.length, r2 = r ∨ (r ∈ B.ro ∧ r2 ∈ B.ro) ∨
      (ks.getD r .frm).apart (ks.getD r2 .frm) = true) ∧
      (B.born.contains r = (ks.getD r .frm).outer)) := fun r hr => by
    have := hall' r (List.mem_range.mpr hr)
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
    refine this.imp id fun ⟨h1, h2⟩ => ⟨fun r2 hr2 => ?_, h2⟩
    have := h1 r2 (List.mem_range.mpr hr2)
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.contains_eq_mem,
      List.contains_eq_mem, decide_eq_true_eq, decide_eq_true_eq] at this
    exact or_assoc.mp this
  intro r hr b len hb
  have hrl : r < ks.length := by
    rw [hlen]; rw [Cut.regions_get] at hb
    by_contra h'; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
  obtain ⟨hin, hpos⟩ := hreg r b len hb
  obtain ⟨hnw, hm⟩ := inK_facts hI hS hin
  have hr' := (hall r hrl).resolve_left (by omega)
  obtain ⟨hpair, hborn⟩ := hr'
  have hkb : ∀ i < len, KB S n m0 identity values (ks.getD r .frm) (b + BitVec.ofNat 64 i) := fun i hi => by
    have := toNat_add_ofNat b i (by unfold NoWrap at hnw; omega)
    exact kb_of hin (by omega) (by omega)
  refine ⟨fun i hi => hk _ (hm i hi), hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun hnb i hi => ?_, fun hb' i hi => ?_⟩
  · have hr2 : r2 < ks.length := by
      rw [hlen]; rw [Cut.regions_get] at hb2
      by_contra h'; rw [List.getElem?_eq_none (by omega)] at hb2; cases hb2
    obtain ⟨hin2, hpos2⟩ := hreg r2 b2 n2 hb2
    rcases hpair r2 hr2 with h | ⟨h1, h2⟩ | h
    · exact absurd h hne
    · rcases hro with h | h
      · exact absurd h1 h
      · exact absurd h2 h
    · exact kd_apart hI hS h hpos hpos2 hin hin2
  · rw [kb_out hI hS (hkb i hi)]
    intro h
    apply hnb
    rw [h, List.contains_eq_mem, decide_eq_true_eq] at hborn
    exact hborn
  · left
    rw [kb_out hI hS (hkb i hi), ← hborn, List.contains_eq_mem, decide_eq_true_eq]
    exact hb'

end

end ProverAsm.Bus.X64.FoldWindow
