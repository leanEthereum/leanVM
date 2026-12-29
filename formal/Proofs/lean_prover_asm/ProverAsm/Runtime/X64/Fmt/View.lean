module

public import ProverAsm.Runtime.X64.Fmt.Kit

/-!
# The bytes that `format!`'s functions use of their run

The same proof serves the program's own run and a claim's, which may read and write only some bytes. A `View` gives
those bytes as
sets fixed at `format_inner`'s entry; the functions' own steps stay in it, and their calls of the runtime have their
stack and their blocks in it.

- `TakesV`: a step relation that takes the steps in the view; `LibV`: what the functions take of the allocator and of
  `memcpy` under it.
- `AtF`: a cut (`At2`) whose regions are in the view. `entryV`, `nextV`, `nextRdV`, `callV` keep it (`entry1`, `next1`,
  `nextRd`, `call1` of the kit), and `walkV` is a walk from it.
- `OwnV`: a region of the function's (`Own`) that the run may read.
-/

namespace ProverAsm.Runtime.X64.Fmt

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- **The bytes that a run of these functions may use**: `rd` those that its own steps read, `wr` those that they write,
`stk` the stack, for the runtime's functions too, and `fr` the runtime's memory at the entry with what was not data
memory then, where the buffer lies: only the runtime's functions write there. -/
class View [Kraken.Labels] where
  rd : BitVec 64 → Prop
  wr : BitVec 64 → Prop
  stk : BitVec 64 → Prop
  fr : BitVec 64 → Prop
  wr_rd : ∀ q, wr q → rd q
  stk_wr : ∀ q, stk q → wr q
  got : ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → ∀ i < 8, rd (gotAddr l + BitVec.ofNat 64 i)

/-- `tr` takes the steps that read and write only the view's bytes. -/
class TakesV [Host] [View] (tr : Steps) : Prop where
  lift : ∀ s P, step1Acc View.rd View.wr Host.exe s P → tr s P

/-- **The library under `tr`**, with `S` bytes of stack, for a caller whose live blocks are `L` and its buffer: the
allocator's calls, and `memcpy` into the buffer. -/
structure LibV [Host] [View] (tr : Steps) (rt : Runtime) (S : Nat) (L : List (BitVec 64 × Nat)) : Prop where
  malloc : ∀ σ, SpecR tr (Kraken.label! "malloc")
    (fun m ↦ (RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false) ∧ σ.live = L ∧
      (∀ q, scratchRet m S q → View.stk q) ∧ ∀ q, σ.own q → View.fr q)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)
  realloc : ∀ σ n0, SpecR tr (Kraken.label! "realloc")
    (fun m ↦ (RtPre rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧
      NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rsi).toNat ∧ m.df = false) ∧ σ.live = (reg m .rdi, n0) :: L ∧
      (∀ q, scratchRet m S q → View.stk q) ∧ (∀ q, σ.own q → View.fr q) ∧ ∀ q, InRange (reg m .rdi) n0 q → View.fr q)
    (fun m m' ↦ let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false)
  memcpy : SpecR tr (Kraken.label! "memcpy")
    (fun m ↦ (MemcpyPre m ∧ StackOk m S ∧ m.df = false) ∧ (∀ q, scratchRet m S q → View.stk q) ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → View.rd q) ∧
      ∃ σ p n, rt.Inv σ m.dmem ∧ LiveApart σ m.dmem ∧ σ.live = (p, n) :: L ∧ (∀ q, σ.own q → View.fr q) ∧
        (∀ q, InRange p n q → View.fr q) ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → InRange p n q)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)

/-- **A cut whose regions are in the view**: those that it writes among the bytes that the run may write. -/
structure AtF [Host] [View] (k : Nat) (m0 : MachineData) (F : Nat) (Out : BitVec 64 → Prop)
    (H : (Nat → BitVec 64) → BitVec 64 → Prop) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) (rel : Option (BitVec 64 → Prop)) : Prop
    extends At2 k m0 F Out H A P g st rel where
  rdV : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n, View.rd (b + BitVec.ofNat 64 i)
  wrV : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → r ∉ A.ro → ∀ i < n,
    View.wr (b + BitVec.ofNat 64 i)

/-- A region that a function uses besides its frame (`Own`), in the view. -/
def OwnV [Kraken.Labels] [View] (σ0 : RtState) (S F : Nat) (X : BitVec 64 → Prop) (m0 : MachineData) (x : BitVec 64 × Nat) : Prop :=
  Own σ0 S F X m0 x ∧ ∀ i < x.2, View.rd (x.1 + BitVec.ofNat 64 i)

end

public section

variable [Host] [View] {k S F : Nat} {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {X Y : BitVec 64 → Prop}
  {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {Sy : SState}

/-- **The entry** (`entry1`), in the view: the stack, the regions, those that the function writes among the bytes that
the run may write. -/
theorem entryV (hpre : RtPre rt S σ0 m0) (hF : F ≤ S) (hX : ∀ p, X p → ¬scratchRet m0 S p)
    (hK : ∀ p, scratchRet m0 S p → View.stk p)
    {rest : List (Nat × Nat)} {labs : List (Label × Nat)} {lw : List Write} {ret : Nat} {ro : List Nat}
    {rs0 : List (BitVec 64 × Nat)} (hrs : (Cut2.entry F rest labs lw ret ro).regions (entryG m0 F labs) =
      (rspOf m0 - BitVec.ofNat 64 F, F + 8) :: rs0)
    (hr : ∀ x ∈ rs0, OwnV σ0 S F X m0 x)
    (hap : ∀ (r r' : Nat) x x', r + 1 ∉ ro → r ≠ r' → rs0[r]? = some x → rs0[r']? = some x' →
      Apart x.1 x.2 x'.1 x'.2)
    (hwr : ∀ (r : Nat) x, r + 1 ∉ ro → rs0[r]? = some x → ∀ i < x.2, View.wr (x.1 + BitVec.ofNat 64 i))
    (hk : ∀ w ∈ lw, ∀ i < w.n, m0.dmem.get? (((Cut2.entry F rest labs lw ret ro).envAt k (entryG m0 F labs) m0).base
      w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval ((Cut2.entry F rest labs lw ret ro).envAt k (entryG m0 F labs) m0)) i))
    (hP : P (entryG m0 F labs) m0) :
    AtF k m0 F (Out σ0 S F X m0) NoH (Cut2.entry F rest labs lw ret ro) P (entryG m0 F labs)
      ⟨m0, Host.addrOf k⟩ (rtRel (Rl σ0 Y)) := by
  have hfs : ∀ i < F + 8, View.wr (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) := fun i hi ↦
    View.stk_wr _ (hK _ ((scratchRet_iff hpre.1).mpr (by have := hpre.1.1; rw [frame_toNat hpre.1 hF hi]; omega)))
  refine ⟨entry1 hpre hF hX hrs (fun x hx ↦ (hr x hx).1) hap hk hP, fun r b n h i hi ↦ ?_, fun r b n h hro i hi ↦ ?_⟩
  · rw [hrs] at h
    rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact View.wr_rd _ (hfs i hi)
    · rw [List.getElem?_cons_succ] at h
      exact (hr _ (List.mem_of_getElem? h)).2 i hi
  · rw [hrs] at h
    rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hfs i hi
    · rw [List.getElem?_cons_succ] at h
      exact hwr r (b, n) hro h i hi

omit [Host] [View] in
/-- **A GOT slot** is the function's to read (`own_got`), in the view. -/
theorem own_gotV [Kraken.Labels] [View] (hpre : RtPre rt S σ0 m0) (hF : F ≤ S)
    (hX : ∀ p, X p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i) {l : Label}
    (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr" := by decide) : OwnV σ0 S F X m0 (gotAddr l, 8) :=
  ⟨own_got hpre hF hX hl, View.got l hl hne⟩

/-- **The regions of the next cut are in the view**: the inherited ones, and the new ones `r ≥ p` by `hnew`. -/
theorem AtF.regs {F : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {rel : Option (BitVec 64 → Prop)} (hA : AtF k m0 F Out H A P g st rel) {σs : List (Nat × Sym)} {ex : List Nat}
    {g' : Nat → BitVec 64} {p : Nat} (hv : GOk σs ex (A.envAt k g st.data) g')
    (hinh : inherits σs ex A.toCut B.toCut p = true) (hro : roOk σs ex A.toCut B.toCut p = true)
    (hnew : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → ∀ i < n,
      View.rd (b + BitVec.ofNat 64 i) ∧ (r ∉ B.ro → View.wr (b + BitVec.ofNat 64 i))) :
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) → ∀ i < n, View.rd (b + BitVec.ofNat 64 i)) ∧
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) → r ∉ B.ro → ∀ i < n,
        View.wr (b + BitVec.ofNat 64 i) := by
  refine ⟨fun r b n hb i hi ↦ ?_, fun r b n hb hr i hi ↦ ?_⟩ <;> by_cases hp : r < p
  · obtain ⟨r', nA, -, hA', hs⟩ := inherited hv hinh hp hb
    exact hA.rdV r' b nA hA' i (Nat.lt_of_lt_of_le hi hs)
  · exact (hnew r (Nat.le_of_not_lt hp) b n hb i hi).1
  · obtain ⟨r', nA, hm, hA', hs⟩ := inherited hv hinh hp hb
    exact hA.wrV r' b nA hA' (roOk_spec hro hp hm hr) i (Nat.lt_of_lt_of_le hi hs)
  · exact (hnew r (Nat.le_of_not_lt hp) b n hb i hi).2 hr

/-- **An edge without new regions** (`next1`). -/
theorem nextV (hA : AtF k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y)))
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B B.rs.length Sy lim = true) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim).all (covered σs [] A B) = true)
    (hP : P' (gOf σs (A.envAt k g st.data)) st1.data) :
    AtF k m0 F (Out σ0 S F X m0) NoH B P' (gOf σs (A.envAt k g st.data)) st1 (rtRel (Rl σ0 Y)) := by
  have h := hok
  simp only [edgeOk2, Bool.and_eq_true] at h
  have hr := hA.regs (g' := gOf σs (A.envAt k g st.data)) (fun _ _ ↦ rfl) h.1.1.1.1.2 h.1.1.1.2
    fun _ hr _ _ hb ↦ absurd (regions_lt hb) (Nat.not_lt.mpr hr)
  exact ⟨next1 hA.toAt2 hm hpc hok hal hbd hcov hP, hr.1, hr.2⟩

/-- **An edge whose new regions the function only reads** (`nextRd`). -/
theorem nextRdV (hpre : RtPre rt S σ0 m0) (hF : F ≤ S) (hYX : ∀ p, Y p → X p)
    (hA : AtF k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y)))
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {p : Nat} (hp : 1 ≤ p)
    (hok : edgeOk2 σs A B p Sy lim = true) (h0 : B.rs[0]? = some (17, F + 8))
    (hro : (List.range B.rs.length).all (fun r ↦ r == 0 || B.ro.contains r) = true) (hb : B.born = [])
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σs (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st1.data)).toNat < q.2)
    (hcov : (A.dirty ++ lim).all (covered σs [] A B) = true)
    (hnew : ∀ r, p ≤ r → ∀ x, (B.regions (gOf σs (A.envAt k g st.data)))[r]? = some x → OwnV σ0 S F X m0 x)
    (hP : P' (gOf σs (A.envAt k g st.data)) st1.data) :
    AtF k m0 F (Out σ0 S F X m0) NoH B P' (gOf σs (A.envAt k g st.data)) st1 (rtRel (Rl σ0 Y)) := by
  have h := hok
  simp only [edgeOk2, Bool.and_eq_true] at h
  have hr := hA.regs (g' := gOf σs (A.envAt k g st.data)) (fun _ _ ↦ rfl) h.1.1.1.1.2 h.1.1.1.2
    fun r hr b n hb i hi ↦ ⟨(hnew r hr (b, n) hb).2 i hi, fun hn ↦ by
      have h1 := List.all_eq_true.mp hro r (List.mem_range.mpr (regions_lt hb))
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h1
      exact absurd (h1.resolve_left (by omega)) hn⟩
  exact ⟨nextRd hpre hF hYX hA.toAt2 hm hpc hp hok h0 hro hb hal hbd hcov (fun r hr x hx ↦ (hnew r hr x hx).1) hP, hr.1, hr.2⟩

/-- **A walk from a cut, under any step relation that takes the steps in the view.** -/
theorem walkV {tr : Steps} [TakesV tr] {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {rel : Option (BitVec 64 → Prop)} {code : List Directive} {jt : List (Nat × Nat)}
    {cuts : List Nat} (hp : NativeRustcX64.Placed code k) (hA : AtF k m0 F Out H A P g st rel) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually tr R st') lv) : Eventually tr R st :=
  At2.walkR TakesV.lift hp hA.toAt2 (fun r b n hr i hi ↦ ⟨hA.rdV r b n hr i hi, fun h ↦ hA.wrV r b n hr h i hi⟩) hw hret cont

omit [View] in
/-- A contract without a stop is one with any stop. -/
theorem SpecOr.of {tr : Steps} {Stp : MachineState → Prop} {entry : Int64} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (h : SpecR tr entry Pc Qc) : SpecOr tr Stp entry Pc Qc := fun m hm ↦ (h m hm).monoR fun _ ↦ .inl

/-- **A call without new regions** (`call1`). -/
theorem callV {tr : Steps} (hYX : ∀ p, Y p → X p) (hA : AtF k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y)))
    (hb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {Stp : MachineState → Prop} (hspec : SpecOr tr Stp (Kraken.label! l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B B.rs.length Sy lim clim [] = true) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim ++ clim).all (covered σs (exOf res resM) A B) = true)
    (hQ : ∀ d2, Qc st1.data d2 → (∀ r, calleeSaved r = true → d2.regs.get64 r = st1.data.regs.get64 r) ∧
      KeptOff (fun p ↦ σ0.own p ∨ Unm m0 p ∨ Y p) st1.data.dmem d2.dmem ∧ SameOutside st1.data.dmem d2.dmem fun a ↦
      InLim (A.envAt k g st.data) clim a ∨ Out σ0 S F X m0 a)
    (hP : ∀ d2, Qc st1.data d2 → P' (gC σs res resM (A.envAt k g st.data) d2) d2) :
    Eventually tr (fun st2 ↦
      AtF k m0 F (Out σ0 S F X m0) NoH B P' (gC σs res resM (A.envAt k g st.data) st2.data) st2 (rtRel (Rl σ0 Y)) ∨
        Stp st2) st1 := by
  have h := hok
  simp only [callOk2, Bool.and_eq_true] at h
  have hr := fun d2 ↦ hA.regs (gC_gok σs res resM (A.envAt k g st.data) d2) h.1.1.1.1.1.1.2 h.1.1.1.1.1.2
    fun _ hr _ _ hb ↦ absurd (regions_lt hb) (Nat.not_lt.mpr hr)
  exact Eventually.monoR (call1 hYX hA.toAt2 hb hm hpc hspec hPc hi hok hal hbd hcov hQ hP) fun st2 h ↦
    h.imp_left fun h ↦ ⟨h, (hr st2.data).1, (hr st2.data).2⟩

end

end ProverAsm.Runtime.X64.Fmt
