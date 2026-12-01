module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Pilot.DaDigestModel
public import X86.Code.F.Kernels_field_map_4c89e21b
public meta import X86.Code.F.Kernels_field_map_4c89e21b
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# Pilot: `keccak_gkr::kernels::field_map`, eight images spread into sixteen byte maps

`field_map(images)` (`crates/stable_prover/keccak_gkr/src/kernels.rs`): for each byte position `o < 16`, the
`ByteMap::new` (`crates/stable_prover/primitives/src/field/lanes/x86.rs`) of byte `o` of each of the eight images:
`matrix |= ((images[c] >> k) & 1) << (c + 8 (7 - k))`. Every loop has a constant trip count, so one walk unrolls
them all. The Rust is stated once over any word type (`Ops`): on 64-bit words it is the contract; on symbolic words
it is decided equal to the walk's output (its `or` absorbs a literal zero, as the executor's does), and evaluation
carries one to the other (`fieldMap_map`).
-/

namespace X86.Pilot.FieldMap

open X86.Sym X86.Code.F.Kernels_field_map_4c89e21b

@[expose] public section

/-- The operations of a byte map over a word type. -/
structure Ops (α : Type) where
  zero : α
  or : α → α → α
  /-- `(x >> k) & 1`. -/
  bit : α → Nat → α
  shl : α → Nat → α

/-- `ByteMap::new` of the eight bytes `img c`. -/
def byteMap {α : Type} (o : Ops α) (img : Nat → α) : α :=
  (List.range 8).foldl (fun acc c =>
    (List.range 8).foldl (fun acc k => o.or acc (o.shl (o.bit (img c) k) (c + 8 * (7 - k)))) acc) o.zero

/-- `field_map`'s byte map `oi`: byte `oi` of each image, `bytes c oi`. -/
def fieldMap {α : Type} (o : Ops α) (bytes : Nat → Nat → α) (oi : Nat) : α := byteMap o fun c => bytes c oi

/-- The Rust's words. -/
def bvOps : Ops (BitVec 64) where
  zero := 0
  or a b := a ||| b
  bit x k := (x >>> k) &&& 1
  shl x s := x <<< s

/-- The executor's terms. -/
def symOps : Ops Sym where
  zero := .lit 0
  or a b := if a = .lit 0 then b else .bin .or .W64 a b
  bit x k := .bin .and .W32 (.bin .shr .W64 x (.lit k)) (.lit 1)
  shl x s := .bin .shl .W64 x (.lit s)

theorem foldl_map {α β : Type} (f : α → β) (g : α → Nat → α) (g' : β → Nat → β)
    (h : ∀ a x, x < 8 → f (g a x) = g' (f a) x) :
    ∀ (l : List Nat), (∀ x ∈ l, x < 8) → ∀ a, f (l.foldl g a) = l.foldl g' (f a)
  | [], _, _ => rfl
  | x :: l, hl, a => by
    simp only [List.foldl_cons]
    rw [foldl_map f g g' h l (fun y hy => hl y (List.mem_cons_of_mem _ hy)), h a x (hl x List.mem_cons_self)]

theorem byteMap_map {α β : Type} (o : Ops α) (o' : Ops β) (f : α → β) (hz : f o.zero = o'.zero)
    (hor : ∀ a b, f (o.or a b) = o'.or (f a) (f b)) (hbit : ∀ a k, k < 8 → f (o.bit a k) = o'.bit (f a) k)
    (hshl : ∀ a s, s < 64 → f (o.shl a s) = o'.shl (f a) s) (img : Nat → α) :
    f (byteMap o img) = byteMap o' fun c => f (img c) := by
  have hr : ∀ x ∈ List.range 8, x < 8 := fun x hx => List.mem_range.mp hx
  unfold byteMap
  rw [← hz]
  refine foldl_map f _ _ (fun acc c hc => ?_) _ hr _
  refine foldl_map f _ _ (fun acc k hk => ?_) _ hr _
  rw [hor, hshl _ _ (by omega), hbit _ _ hk]

theorem fieldMap_map {α β : Type} (o : Ops α) (o' : Ops β) (f : α → β) (hz : f o.zero = o'.zero)
    (hor : ∀ a b, f (o.or a b) = o'.or (f a) (f b)) (hbit : ∀ a k, k < 8 → f (o.bit a k) = o'.bit (f a) k)
    (hshl : ∀ a s, s < 64 → f (o.shl a s) = o'.shl (f a) s) (bytes : Nat → Nat → α) (oi : Nat) :
    f (fieldMap o bytes oi) = fieldMap o' (fun c oi => f (bytes c oi)) oi :=
  byteMap_map o o' f hz hor hbit hshl _

/-- A byte map reads only its eight images. -/
theorem byteMap_congr {α : Type} (o : Ops α) (img img' : Nat → α) (h : ∀ c < 8, img c = img' c) :
    byteMap o img = byteMap o img' := by
  unfold byteMap
  exact foldl_map id _ _ (fun acc c hc => by rw [h c hc]; rfl) _ (fun x hx => List.mem_range.mp hx) _

/-- The images (region 0), the output (region 1), the stack from 272 below RSP to the return address (region 2). -/
def S0 : SState := init [128, 128, 280] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0), (.rsp, .ptr 2 272)]

-- The images copied to the stack, to the column loop's head.
sym_walk wA := run code jumps [14] 0 S0

/-- The callee-saved registers the function does not push. -/
def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rax == some (.ptr 2 136) && wA.S0.reg .rcx == some (.lit 0) &&
    wA.S0.reg .rsp == some (.ptr 2 128) && wA.S0.reg .rdi == some (.ptr 1 0) &&
    kept5.all (fun q => wA.S0.reg q == some (.reg q)) &&
    (List.range 16).all (fun j => loadSym wA.S0.mem 2 (136 + 8 * j) 8 == .load 0 (8 * j) 8) &&
    loadSym wA.S0.mem 2 264 8 == .reg .rbx && writesWithin wA.S0 [(2, 136, 272)] &&
    wA.S0.regions == [128, 128, 280]) = true := by decide +kernel

/-- Byte `oi` of image `c` as column `oi`'s walk reads it from the stack copy (region 1 of `SC`). -/
def byteT (c oi : Nat) : Sym :=
  .un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 1 (136 + oi + 16 * c) 1))))

/-- At the head of column `c`: the output (region 0), the stack (region 1). -/
def SC (c : Nat) : SState :=
  init [128, 280] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 128), (.rax, .ptr 1 ((136 + c : Nat) : Int)), (.rcx, .lit c)]

/-- Column `c`'s walk. -/
def wC (c : Nat) : Option (List Leaf) := run code jumps [14] 14 (SC c)

/-- Column `c`'s walk stores its byte map and returns to the head, or, the last, also copies the sixteen maps out
and returns. -/
def cOk (c : Nat) : Bool :=
  match wC c with
  | some [lf] =>
    if c < 15 then
      lf.stop == .at 14 && lf.S.reg .rax == some (.ptr 1 ((137 + c : Nat) : Int)) &&
        lf.S.reg .rcx == some (.lit (c + 1)) && lf.S.reg .rsp == some (.ptr 1 128) &&
        lf.S.reg .rdi == some (.ptr 0 0) && kept5.all (fun q => lf.S.reg q == some (.reg q)) &&
        loadSym lf.S.mem 1 (8 + 8 * c) 8 == fieldMap symOps byteT c &&
        writesWithin lf.S [(1, 0, 8), (1, 8 + 8 * c, 16 + 8 * c)] && lf.S.regions == [128, 280]
    else
      lf.stop == .ret (.load 1 272 8) && lf.S.reg .rsp == some (.ptr 1 280) &&
        lf.S.reg .rbx == some (.load 1 264 8) && kept5.all (fun q => lf.S.reg q == some (.reg q)) &&
        (List.range 15).all (fun j => loadSym lf.S.mem 0 (8 * j) 8 == .load 1 (8 + 8 * j) 8) &&
        loadSym lf.S.mem 0 120 8 == fieldMap symOps byteT 15 &&
        writesWithin lf.S [(0, 0, 128), (1, 0, 8), (1, 128, 136)] && lf.S.regions == [128, 280]
  | _ => false

theorem c_ok : ∀ c < 16, cOk c = true := by decide +kernel

section
variable [XHostV]

def inOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- The stack the function uses: 272 bytes below RSP (its locals, its red zone, the push). -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 272

/-- Byte `oi` of image `c` (an `F128`, its 16 bytes little-endian at `16 c`). -/
def imgByte (m : MachineData) (c oi : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((word m.dmem (inOf m + BitVec.ofNat 64 (16 * c + 8 * (oi / 8)))).toNat / 2 ^ (8 * (oi % 8)) % 256)

/-- The precondition: the images, the output and the stack from 272 below RSP to the return address data memory,
apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  iMap : Mapped m.dmem (inOf m) 128
  iNw : NoWrap (inOf m) 128
  oMap : Mapped m.dmem (outOf m) 128
  oNw : NoWrap (outOf m) 128
  kMap : Mapped m.dmem (B m) 280
  kNw : NoWrap (B m) 280
  io : Apart (inOf m) 128 (outOf m) 128
  ik : Apart (inOf m) 128 (B m) 280
  ok : Apart (outOf m) 128 (B m) 280

/-- The postcondition: output word `oi` is the Rust's byte map `oi`; every byte but the output's and the stack's below
RSP as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ oi < 16, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * oi)) = fieldMap bvOps (imgByte m) oi) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 128 p ∨ InRange (B m) 272 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [XHostV] in
theorem sc : ∀ j < 64, (BitVec.setWidth Width.W8.bits (BitVec.ofNat 64 j)).toNat &&& 63 = j := by decide

omit [XHostV] in
theorem b_add (m : MachineData) : B m + BitVec.ofNat 64 272 = rspOf m := BitVec.sub_add_cancel _ _

theorem eval_or (E : Env) (a b : Sym) : (symOps.or a b).eval E = bvOps.or (a.eval E) (b.eval E) := by
  by_cases h : a = .lit 0
  · subst h
    simp only [symOps, bvOps, ↓reduceIte]
    exact BitVec.zero_or.symm
  · simp only [symOps, bvOps, h, ↓reduceIte, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem eval_bit (E : Env) (a : Sym) (k : Nat) (hk : k < 8) :
    (symOps.bit a k).eval E = bvOps.bit (a.eval E) k := by
  simp only [symOps, bvOps, Sym.eval, BinOp.apply, ext_W64, low_W64, shiftCount, shiftMask]
  rw [show (low .W8 (BitVec.ofNat 64 k)).toNat &&& 63 = k from sc k (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
  rw [show (Sym.eval E a).ushiftRight k = Sym.eval E a >>> k from rfl, BitVec.toNat_ushiftRight,
    show (1 : BitVec 64).toNat = 1 from rfl, show 1 % 2 ^ 64 % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod,
    Nat.and_one_is_mod]
  omega

theorem eval_shl (E : Env) (a : Sym) (s : Nat) (hs : s < 64) :
    (symOps.shl a s).eval E = bvOps.shl (a.eval E) s := by
  simp only [symOps, bvOps, Sym.eval, BinOp.apply, ext_W64, shiftCount, shiftMask, low]
  rw [sc s hs, BitVec.setWidth_eq]

omit [XHostV] in
/-- The zero extensions around a byte the walk reads keep its value. -/
theorem wrap_eval (x : BitVec 64) (hx : x.toNat < 256) :
    UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 x))) =
      x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, Sym.bytesOf, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

/-- At column `t`'s head: the images copied to the stack, the byte maps of the columns before stored. -/
structure CHead (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 14)
  lt : t < 16
  rax : st.data.regs.get64 .rax = B m + BitVec.ofNat 64 (136 + t)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 t
  rsp : rspOf st.data = B m + BitVec.ofNat 64 128
  rdi : st.data.regs.get64 .rdi = outOf m
  copy : ∀ j < 16, word st.data.dmem (B m + BitVec.ofNat 64 (136 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (8 * j))
  sbx : word st.data.dmem (B m + BitVec.ofNat 64 264) = m.regs.get64 .rbx
  ret : word st.data.dmem (B m + BitVec.ofNat 64 272) = word m.dmem (rspOf m)
  cs : ∀ r ∈ kept5, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (InRange (B m) 272)
  done : ∀ j < t, word st.data.dmem (B m + BitVec.ofNat 64 (8 + 8 * j)) = fieldMap bvOps (imgByte m) j

/-- A column's environment. -/
abbrev EC (m d : MachineData) : Env := Env.ofMachine d [(outOf m, 128), (B m, 280)] (fun _ => 0) 0

/-- A byte of the stack copy, as the model's. -/
theorem byte_ok {k : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState} (hH : CHead k m t st)
    {c oi : Nat} (hc : c < 8) (hoi : oi < 16) : (byteT c oi).eval (EC m st.data) = imgByte m c oi := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  show UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32
    ((Sym.load 1 (136 + oi + 16 * c) 1).eval (EC m st.data))))) = _
  have hb := UInt8.toNat_lt ((st.data.dmem.get? (B m + BitVec.ofNat 64 (136 + oi + 16 * c))).getD 0)
  rw [eval_load1 (r := 1) rfl, wrap_eval _ (by rw [BitVec.toNat_ofNat]; omega)]
  have ha : B m + BitVec.ofNat 64 (136 + oi + 16 * c) =
      B m + BitVec.ofNat 64 (136 + 8 * (2 * c + oi / 8)) + BitVec.ofNat 64 (oi % 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 136 + 8 * (2 * c + oi / 8) + oi % 8 = 136 + oi + 16 * c by omega]
  have hmap : Mapped st.data.dmem (B m + BitVec.ofNat 64 (136 + 8 * (2 * c + oi / 8))) 8 :=
    (hpre.kMap.shift (by omega)).of_kept hH.kept
  rw [ha, X86.Pilot.DaDigestModel.byte_of_word hmap (hH.copy _ (by omega)) (Nat.mod_lt _ (by decide)),
    show ∀ n, (UInt8.ofNat n).toNat = n % 2 ^ 8 from fun n => BitVec.toNat_ofNat n 8,
    show (256 : Nat) ^ (oi % 8) = 2 ^ (8 * (oi % 8)) by rw [Nat.pow_mul],
    show 8 * (2 * c + oi / 8) = 16 * c + 8 * (oi / 8) by omega]
  rfl

/-- A column's byte map, from the walk's term. -/
theorem col_eval {k : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState} (hH : CHead k m t st)
    {oi : Nat} (hoi : oi < 16) : (fieldMap symOps byteT oi).eval (EC m st.data) = fieldMap bvOps (imgByte m) oi := by
  rw [fieldMap_map symOps bvOps (fun s => s.eval (EC m st.data)) rfl (eval_or _) (eval_bit _) (eval_shl _)]
  exact byteMap_congr _ _ _ fun c hc => byte_ok hpre hH hc hoi

/-- **A column**: its byte map stored; the head with the next, or, after the last, the maps copied out and the
return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hH : CHead k m t st) : Eventually (stepX) (fun st' => Ret m st' ∨ CHead k m (t + 1) st') st := by
  have hlt := hH.lt
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  have ok := hpre.ok
  unfold NoWrap at k0 o0
  unfold Apart at ok
  have hwf : (EC m st.data).WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hH.kept, hpre.oNw⟩,
    ⟨hpre.kMap.of_kept hH.kept, hpre.kNw⟩, trivial⟩ (by simp [hpre.ok])
  have hm : Match (EC m st.data) (SC t) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rdi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hH.rsp.trans (eval_ptr rfl 128).symm, hH.rax.trans (eval_ptr rfl (136 + t)).symm, hH.rcx, trivial⟩
      trivial trivial trivial
  have hok := c_ok t hlt
  unfold cOk at hok
  split at hok
  next lf hlf =>
    split at hok
    next h15 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hstop, hax⟩, hcx⟩, hsp⟩, hdi⟩, hk5⟩, hw⟩, hww⟩, hr⟩ := hok
      refine walk_then hp hlf hwf ⟨show Stop.RetOk (EC m st.data) k lf.stop by rw [hstop]; trivial, trivial⟩
        hH.pc hm
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inr ?_), trivial⟩
      rw [hstop] at hpc'
      have hf : SameOutside st.data.dmem st'.data.dmem
          (fun q => InRange (B m) 8 q ∨ InRange (B m + BitVec.ofNat 64 (8 + 8 * t)) 8 q) :=
        (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;>
            simp only [EC, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.some.injEq, Prod.mk.injEq] at hbq <;>
            obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at h1 h2
          · exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
          · exact .inr ((inRange_add_iff (by omega)).mpr ⟨by omega, by omega⟩)
      have hkeep : ∀ o, o + 8 ≤ 280 → (o + 8 ≤ 8 + 8 * t ∨ 16 + 8 * t ≤ o) → 8 ≤ o →
          word st'.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
        fun o h1 h2 h3 => hf.word fun i hi => by rintro (h | h) <;> revert h <;> range_omega
      have hres : word st'.data.dmem (B m + BitVec.ofNat 64 (8 + 8 * t)) = fieldMap bvOps (imgByte m) t := by
        rw [hm'.word hwf (r := 1) (o := 8 + 8 * t) (sz := 280) (by rw [hr]; rfl) rfl (by omega), hw]
        exact col_eval hpre hH hlt
      refine ⟨hpc', by omega, ?_, ?_, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 128),
        (hm'.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
        fun j hj => (hkeep _ (by omega) (by omega) (by omega)).trans (hH.copy j hj),
        (hkeep 264 (by decide) (by omega) (by decide)).trans hH.sbx,
        (hkeep 272 (by decide) (by omega) (by decide)).trans hH.ret,
        fun r hr' => (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hr'))).trans (hH.cs r hr'),
        hm'.df.trans hH.df, hH.kept.trans (hm'.kept hwf), (hH.frame.trans hf).mono fun q h => ?_,
        fun j hj => ?_⟩
      · rw [hm'.regs .rax _ hax, eval_ptr rfl (137 + t), show 137 + t = 136 + (t + 1) by omega]
      · rw [hm'.regs .rcx _ hcx]
        rfl
      · rcases h with h | h | h
        · exact h
        · exact h.mono (by decide)
        · exact h.widen (by omega) (hpre.kNw.mono (by omega)) (by decide)
      · rcases Nat.lt_or_ge j t with h | h
        · exact (hkeep _ (by omega) (by omega) (by omega)).trans (hH.done j h)
        · obtain rfl : j = t := by omega
          exact hres
    next h15 =>
      have ht : t = 15 := by omega
      subst ht
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hsp⟩, hbx⟩, hk5⟩, hw⟩, hw15⟩, hww⟩, hr⟩ := hok
      refine walk_then hp hlf hwf ⟨show Stop.RetOk (EC m st.data) k lf.stop by rw [hstop]; trivial, trivial⟩
        hH.pc hm
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inl ?_), trivial⟩
      rw [hstop] at hpc'
      have hf : SameOutside st.data.dmem st'.data.dmem
          (fun q => InRange (outOf m) 128 q ∨ InRange (B m) 8 q ∨ InRange (B m + BitVec.ofNat 64 128) 8 q) :=
        (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;>
            simp only [EC, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.some.injEq, Prod.mk.injEq] at hbq <;>
            obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at h1 h2
          · exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
          · exact .inr (.inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
          · exact .inr (.inr ((inRange_add_iff (by omega)).mpr ⟨by omega, by omega⟩))
      have hkeep : ∀ o, o + 8 ≤ 280 → 136 ≤ o →
          word st'.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
        fun o h1 h2 => hf.word fun i hi => by rintro (h | h | h) <;> revert h <;> range_omega
      have hlK : ∀ o, o + 8 ≤ 280 → (Sym.load 1 o 8).eval (EC m st.data) =
          word st.data.dmem (B m + BitVec.ofNat 64 o) :=
        fun o ho => load_eq (r := 1) rfl (hpre.kMap.of_kept hH.kept) ho
      refine ⟨?_, ?_, fun oi hoi => ?_, (hH.frame.trans hf).mono fun q h => ?_, fun r hr' => ?_,
        hH.kept.trans (hm'.kept hwf), hm'.df.trans hH.df⟩
      · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 272 8).eval (EC m st.data)) := hpc'
        rw [hpc0, hlK 272 (by decide), hH.ret]
        rfl
      · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
        refine (eval_ptr (env := EC m st.data) (r := 1) (sz := 280) rfl 280).trans ?_
        rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
      · rw [hm'.word hwf (r := 0) (o := 8 * oi) (sz := 128) (by rw [hr]; rfl) rfl (by omega)]
        rcases Nat.lt_or_ge oi 15 with h | h
        · rw [beq_iff_eq.mp (List.all_eq_true.mp hw oi (List.mem_range.mpr h)), hlK _ (by omega)]
          exact hH.done oi h
        · obtain rfl : oi = 15 := by omega
          rw [hw15]
          exact col_eval hpre hH (by decide)
      · rcases h with h | h | h | h
        · exact .inr h
        · exact .inl h
        · exact .inr (h.mono (by decide))
        · exact .inr (h.widen (by omega) (hpre.kNw.mono (by omega)) (by decide))
      · have hcases : r = .rbx ∨ r ∈ kept5 := by cases r <;> simp_all [calleeSaved, kept5]
        rcases hcases with rfl | hmem
        · rw [hm'.regs .rbx _ hbx, hlK 264 (by decide)]
          exact hH.sbx
        · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hmem))).trans (hH.cs r hmem)
  next => exact absurd hok Bool.false_ne_true

/-- **The contract**: placed anywhere, `field_map` writes the sixteen byte maps of the eight images. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(inOf m, 128), (outOf m, 128), (B m, 280)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of
    ⟨⟨hpre.iMap, hpre.iNw⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.kMap, hpre.kNw⟩, trivial⟩
    (by simp [E, hpre.io, hpre.ik, hpre.ok])
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 272).trans (b_add m)).symm, trivial⟩
      trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax, hcx⟩, hsp⟩, hdi⟩, hk5⟩, hcp⟩, hbx⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf : SameOutside m.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 136) (272 - 136)) :=
    hm1.sameOutside_range hwf hww (r := 2) (sz := 280) (lo := 136) (hi := 272) rfl (hpre.kNw.mono (by decide))
      (by decide)
  have hw1 : ∀ o, o + 8 ≤ 280 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 2 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 2) (by rw [hr]; rfl) rfl ho
  have hH : CHead k m 0 st1 := by
    refine ⟨hpc1, by decide, (hm1.regs .rax _ hax).trans (eval_ptr rfl 136), hm1.regs .rcx _ hcx,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128),
      (hm1.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), fun j hj => ?_, ?_, ?_,
      fun r hr' => hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hr')), hm1.df, hm1.kept hwf,
      hf.mono fun q h => h.widen (by omega) (hpre.kNw.mono (by omega)) (by decide), fun j hj => absurd hj (by omega)⟩
    · rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hcp j (List.mem_range.mpr hj))]
      exact load_eq (r := 0) rfl hpre.iMap (by omega)
    · rw [hw1 264 (by decide), hbx]
      rfl
    · rw [hf.word fun i hi => by range_omega, b_add]
  exact Sym.loop (Q := Ret m) (fun n st => ∃ t, n = 16 - t ∧ CHead k m t st)
    (fun _ st ⟨t, hn, hH⟩ => Eventually.mono (turn hp hpre st hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨16 - (t + 1), by have := hH.lt; omega, t + 1, rfl, hH'⟩)
    ⟨0, rfl, hH⟩

end

end

end X86.Pilot.FieldMap
