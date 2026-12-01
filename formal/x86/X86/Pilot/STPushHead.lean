module

public import X86.Pilot.STPushStore
public meta import X86.Code.F.Push_e369d0fd
public meta import X86.Sym

/-!
# `Hints::push`: the contract, the call of `Hints::stream`

`Pre`: the stack, the entry's header, `Hints::stream`'s precondition at every machine the pushes may leave (`st`),
the hints' header and block and each stream's vector apart from the stack, each stream's vector with room for a
growth. `Post`: `Hints::stream`'s postcondition from the machine at its call, then `VPush` of the entry's words onto
the vector it returned. `toP`: the facts at directive 10 assembled from a stream's vector at `r` (`P.mk'`).
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STPushWalks
  X86.Code.F.Push_e369d0fd

@[expose] public section

variable [AllocModel]

/-- Stream `i`'s vector's header. -/
def svA (d : DataMem) (v : BitVec 64) (i : Nat) : BitVec 64 := ptrAt d v + BitVec.ofNat 64 (48 * i + 24)

/-- The machines `Hints::stream` may be called in: RSP at the frame's base, the arguments, memory the entry's but the
frame. -/
structure AtCall (m m1 : MachineData) : Prop where
  rsp : rspOf m1 = B m
  rdi : reg m1 .rdi = reg m .rdi
  rsi : reg m1 .rsi = reg m .rsi
  rdx : reg m1 .rdx = reg m .rdx
  df : m1.df = m.df
  fr : SameOutside m.dmem m1.dmem (InRange (B m) 48)
  kept : Kept m.dmem m1.dmem

/-- **`Hints::push`'s precondition**. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 328 m
  al : (rspOf m).toNat % 16 = 8
  eM : Mapped m.dmem (eOf m) 24
  eN : NoWrap (eOf m) 24
  eW : Apart (eOf m) 24 (W m) (stack + 336)
  st : ∀ m1, AtCall m m1 → STStream.Pre m1
  vW : Apart (reg m .rdi) 24 (W m) (stack + 336)
  bW : capAt m.dmem (reg m .rdi) ≠ 0 →
    Apart (ptrAt m.dmem (reg m .rdi)) (capAt m.dmem (reg m .rdi) * 48) (W m) (stack + 336)
  sv : ∀ i < lenAt m.dmem (reg m .rdi), VecAt m.dmem (svA m.dmem (reg m .rdi) i) 24 ∧
    (capAt m.dmem (svA m.dmem (reg m .rdi) i) ≠ 0 → Apart (ptrAt m.dmem (svA m.dmem (reg m .rdi) i))
      (capAt m.dmem (svA m.dmem (reg m .rdi) i) * 24) (W m) (stack + 336)) ∧
    (lenAt m.dmem (svA m.dmem (reg m .rdi) i) = capAt m.dmem (svA m.dmem (reg m .rdi) i) →
      ncap 24 (capAt m.dmem (svA m.dmem (reg m .rdi) i)) * 24 ≤ 2 ^ 63 - 8)

/-- **`Hints::push`'s postcondition**: `Hints::stream`'s postcondition from a machine at its call (`AtCall`) to `mS`,
then the entry's words pushed onto the vector at `mS`'s RAX; the callee-saved registers kept, data memory outside the
vector's old block kept. -/
def Post (m m' : MachineData) : Prop :=
  ∃ m1 mS, AtCall m m1 ∧ STStream.Post m1 mS ∧
    VPush (reg mS .rax) (ewords m) mS.dmem m'.dmem (InRange (W m) (stack + 328)) ∧
    (∀ q, calleeSaved q = true → reg m' q = reg m q) ∧
    KeptOut mS.dmem m'.dmem (InRange (ptrAt mS.dmem (reg mS .rax)) (blkAt mS.dmem (reg mS .rax) 24)) ∧
    m'.df = m.df


/-- The stack facts as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have h0 := hpre.stk.sp
  have hW : (W m).toNat = (rspOf m).toNat - (stack + 328) := by
    show (rspOf m - BitVec.ofNat 64 (stack + 328)).toNat = _
    exact toNat_below (by omega)
  have hB : (B m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have w0 : NoWrap (W m) (stack + 328 + 8) := hpre.stk.wNw
  have wG : Apart (W m) (stack + 328 + 8) base size := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0
  unfold Apart at wG
  exact ⟨hB, hW, h0, by omega_only [w0], by omega_only [wG], b0⟩

/-- A byte apart from the stack window. -/
def Off (m : MachineData) (a : BitVec 64) : Prop := (W m).toNat + (stack + 336) ≤ a.toNat ∨ a.toNat < (W m).toNat

theorem off_of_apart {m : MachineData} {a : BitVec 64} {n i : Nat} (ha : NoWrap a n)
    (h : Apart a n (W m) (stack + 336)) (hi : i < n) : Off m (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at ha
  unfold Apart at h
  unfold Off
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem off_notB {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h : Off m a) : ¬InRange (B m) 48 a := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geo hpre
  unfold Off at h
  intro hin
  rw [inRange_iff (by omega_only [hB, h0, w0])] at hin
  omega_only [hin, h, hB, hW, h0]

theorem off_notW {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : n ≤ stack + 336) (h : Off m a) :
    ¬InRange (W m) n a := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geo hpre
  unfold Off at h
  intro hin
  rw [inRange_iff (by omega_only [w0, hn])] at hin
  omega_only [hin, h, hn]

/-- **The facts at directive 10** from the stream's vector at `r`: the registers `Hints::stream` keeps, the frame's
words, the window. -/
theorem P.mk' {m m1 mS : MachineData} (hpre : Pre m) (hA : AtCall m m1) (hsv : SavedOut m1 mS (fun _ => False) ∨
      SavedOut m1 mS (InRange (STStream.ptrM m1) (STStream.blkM m1)))
    (h14 : reg m1 .r14 = word m.dmem (eOf m)) (h15 : reg m1 .r15 = word m.dmem (eOf m + BitVec.ofNat 64 8))
    (h12 : reg m1 .r12 = word m.dmem (eOf m + BitVec.ofNat 64 16)) (hbp : reg m1 .rbp = reg m .rbp)
    (hsp : rspOf mS = rspOf m1 + 8#64) (hws : WordsAt mS.dmem (B m) (ws m))
    (hwM : Mapped mS.dmem (W m) (stack + 336)) {r : BitVec 64} (hV : VecAt mS.dmem r 24)
    (hrM : Mapped mS.dmem r 24) (hrN : NoWrap r 24) (hrG : Apart r 24 base size) (hrW : Apart r 24 (W m) (stack + 336))
    (hbW : capAt mS.dmem r ≠ 0 → Apart (ptrAt mS.dmem r) (capAt mS.dmem r * 24) (W m) (stack + 336))
    (hfit : lenAt mS.dmem r = capAt mS.dmem r → ncap 24 (capAt mS.dmem r) * 24 ≤ 2 ^ 63 - 8)
    (hrax : reg mS .rax = r) : P m r mS := by
  have hcs : ∀ q, calleeSaved q = true → reg mS q = reg m1 q := by
    rcases hsv with h | h <;> exact h.1
  have hdf : mS.df = m1.df := by rcases hsv with h | h <;> exact h.2.2
  exact ⟨hrax, (hcs .r14 rfl).trans h14, (hcs .r15 rfl).trans h15, (hcs .r12 rfl).trans h12,
    (hcs .rbp rfl).trans hbp, by rw [hsp, hA.rsp], hws, hdf.trans (hA.df.trans hpre.stk.df), hwM,
    hpre.stk.wNw, hpre.stk.wG, hpre.stk.sp, hpre.al, hV, hrM, hrN, hrG, hrW, hbW, hfit⟩

variable [XHostV]

end

end X86.Pilot.STPush
