module

public import ProverAsm.Bus.X64.LayoutOf.Fn.OffCuts
public import ProverAsm.Bus.X64.LayoutOf.Fn.OffDrop
public import ProverAsm.Bus.X64.LayoutOf.Fn.OffWords
import ProverAsm.Heavy

/-!
# `offset_coords`: the steps of its loop

- `OffTo`: the contract, for coordinates of height at most `h`;
- `Hdr`: the ghosts at the loop's head; `HeadP`: the state there, `c` the next coordinate; `OpenP`: `c` open; `EndP`:
the loop's end;
- `open_step`: the element opens; `jump_arm`: its tag's arm; `next_step`: the arm's end.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn.Off

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks SpecTo live_apart inRegions_append inRegions_perm inRegions_one
  inRegions_nil Same leafWord off_off)
open ProverX64V3Clmul.Witness.LayoutOffsetCoords

set_option linter.unusedSectionVars false

@[expose] public section

/-- The symbol. -/
def offLabel : Label := "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout13offset_coords"

/-- What `offset_coords` takes: `cs` at RDX, their heap blocks `hb`, the base in RSI; the loaded image. -/
def OffPre [Kraken.Labels] (S h base : Nat) (cs : List Coord) (hb : List Blk) (σ : RtState) (m : MachineData) : Prop :=
  VecE CoordE 32 m.dmem (reg m .rdx) cs hb ∧ (reg m .rsi).toNat = base ∧ OffsOk base cs ∧ coordsHeight cs ≤ h ∧
    ImageRead layoutImage σ S ((reg m .rdi, 24) :: (reg m .rdx, 24) :: hb) m

/-- **The contract of `offset_coords`**, for coordinates of height at most `h`: the coordinates at RDI, each with the
base added to its columns, in the same heap blocks. -/
def OffTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S h : Nat) : Prop :=
  ∀ (base : Nat) (cs : List Coord) (hb : List Blk),
    CTo Stp rt S offLabel (fun m ↦ objAt m [(.rdi, 24), (.rdx, 24)]) (fun m ↦ [(reg m .rdi, 24)]) hb
      (OffPre S h base cs hb)
      fun m came m' ↦ came = hb ∧ VecE CoordE 32 m'.dmem (reg m .rdi) (cs.map (offsetCoord base)) hb

/-- The call. -/
def pm (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (hb r0 : List Blk) : Pm :=
  ⟨rt, S, 176, σ, m, [(reg m .rdi, 24)], hb, r0⟩

/-- The ghosts at element `i` of `n`: the capacity, the buffer, its end, the element, the bytes that remain. -/
def Hdr (n i : Nat) (g : Nat → BitVec 64) : Prop :=
  HdrOk (g 30).toNat (g 31) n ∧ (g 31).toNat + 32 * (g 30).toNat < 2 ^ 64 ∧ g 33 = off (g 31) (32 * n) ∧
    g 40 = off (g 31) (32 * i) ∧ (g 41).toNat = 32 * (n - i) ∧ i < n

/-- The buffer. -/
def bufG (g : Nat → BitVec 64) : List Blk := bufB (g 31) 32 (g 30).toNat

/-- At the head: `xs` are done, `c` and `ys` remain. -/
def HeadP (base : Nat) (hb : List Blk) (xs : List Coord) (c : Coord) (ys : List Coord) (h1 h2 : List Blk)
    (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Hdr (xs.length + ys.length + 1) xs.length g ∧ hb = h1 ++ h2 ++ bufG g ∧
    ArrAt CoordE 32 d (g 31) (xs.map (offsetCoord base)) h1 ∧ ArrAt CoordE 32 d (g 40) (c :: ys) h2

/-- One element open, its heap blocks `hc`. -/
def OpenP (base : Nat) (hb : List Blk) (xs ys : List Coord) (h1 hc h2 : List Blk) (g : Nat → BitVec 64) (d : DataMem) :
    Prop :=
  Hdr (xs.length + ys.length + 1) xs.length g ∧ hb = h1 ++ (hc ++ h2) ++ bufG g ∧
    ArrAt CoordE 32 d (g 31) (xs.map (offsetCoord base)) h1 ∧ ArrAt CoordE 32 d (off (g 40) 32) ys h2

/-- At an arm. -/
def ArmP (base : Nat) (hb : List Blk) (xs : List Coord) (c : Coord) (ys : List Coord) (h1 hc h2 : List Blk)
    (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  OpenP base hb xs ys h1 hc h2 g d ∧ g 47 = off (g 40) 32 ∧ WOk c (g 48) (g 42) (g 43) (g 44) hc d

/-- At the loop's end. -/
def EndP (base : Nat) (hb : List Blk) (cs : List Coord) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  BufAt CoordE 32 d (g 30).toNat (g 31) (cs.map (offsetCoord base)) hb ∧
    g 34 = off (g 31) (32 * cs.length) ∧
    (g 31).toNat + 32 * cs.length < 2 ^ 64

end

public section

variable [Host] {rt : Runtime} {S k n i base : Nat} {σ σ' : RtState} {m : MachineData} {hb r0 h1 hc h2 : List Blk}
  {xs ys : List Coord} {c : Coord} {g : Nat → BitVec 64} {st : MachineState} {d d' : DataMem}

theorem Hdr.elem (h : Hdr n i g) : (g 40).toNat = (g 31).toNat + 32 * i ∧ 32 * i + 32 ≤ 32 * (g 30).toNat ∧
    (g 31, 32 * (g 30).toNat) ∈ bufG g ∧ NoWrap (g 40) 32 := by
  obtain ⟨⟨h1, -⟩, h2, -, h3, -, h4⟩ := h
  have e : (g 40).toNat = (g 31).toNat + 32 * i := by
    rw [h3]
    exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  exact ⟨e, by omega, mem_bufB (by omega), by unfold NoWrap; omega⟩

/-- The element is a part of the buffer. -/
theorem Hdr.part (h : Hdr n i g) {y : BitVec 64} (hy : InRange (g 40) 32 y) : InRegions (bufG g) y := by
  obtain ⟨e1, e2, e3, e4⟩ := h.elem
  refine ⟨_, e3, ?_⟩
  have h2 := h.2.1
  rw [NativeRustcX64.Sym.inRange_iff e4] at hy
  refine (NativeRustcX64.Sym.inRange_iff ?_).mpr ?_
  · show (g 31).toNat + 32 * (g 30).toNat ≤ _
    omega
  · show (g 31).toNat ≤ _ ∧ _ < (g 31).toNat + 32 * (g 30).toNat
    omega

/-- An element's bytes, by their place in the buffer. -/
theorem Hdr.place (h : Hdr n i g) {j : Nat} (hj : j < 32 * n) (hne : j < 32 * i ∨ 32 * i + 32 ≤ j) :
    InRegions (bufG g) (g 31 + BitVec.ofNat 64 j) ∧ ¬ InRange (g 40) 32 (g 31 + BitVec.ofNat 64 j) := by
  obtain ⟨e1, e2, e3, e4⟩ := h.elem
  have h2 := h.2.1
  have h3 := h.1.1
  refine ⟨⟨_, e3, inRange_base (by omega)⟩, fun hy ↦ ?_⟩
  rw [NativeRustcX64.Sym.inRange_iff e4, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at hy
  omega

/-- **The state moves** to a memory with the same bytes, but for the open element and its blocks. -/
theorem OpenP.move (h : OpenP base hb xs ys h1 hc h2 g d)
    (hs : ∀ y, InRegions (h1 ++ h2 ++ bufG g) y → ¬ InRange (g 40) 32 y → d'.get? y = d.get? y)
    (hd : ∀ y, InRegions (h1 ++ h2) y → ¬ InRange (g 40) 32 y) : OpenP base hb xs ys h1 hc h2 g d' := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  have hin : ∀ y, InRegions (h1 ++ h2) y → d'.get? y = d.get? y := fun y hy ↦
    hs y (inRegions_append.mpr (.inl hy)) (hd y hy)
  have hpl : ∀ j < 32 * (xs.length + ys.length + 1), (j < 32 * xs.length ∨ 32 * xs.length + 32 ≤ j) →
      d'.get? (g 31 + BitVec.ofNat 64 j) = d.get? (g 31 + BitVec.ofNat 64 j) := fun j hj hne ↦ by
    obtain ⟨p1, p2⟩ := e1.place hj hne
    exact hs _ (inRegions_append.mpr (.inr p1)) p2
  refine ⟨e1, e2, e3.move coordE_movable (fun j hj ↦ ?_) fun y hy ↦ hin y (inRegions_append.mpr (.inl hy)),
    e4.move coordE_movable (fun j hj ↦ ?_) fun y hy ↦ hin y (inRegions_append.mpr (.inr hy))⟩
  · rw [List.length_map] at hj
    exact hpl j (by omega) (.inl hj)
  · have e : off (g 40) 32 + BitVec.ofNat 64 j = g 31 + BitVec.ofNat 64 (32 * xs.length + 32 + j) := by
      rw [e1.2.2.2.1, off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          Nat.add_assoc]
    rw [e]
    exact hpl _ (by omega) (.inr (by omega))

/-- The other elements' heap blocks and the open one's are apart from the buffer. -/
theorem heap_apart {op : List Blk} {P : DataMem → Prop} {dd : MachineData}
    (H : HeldO (pm rt S σ m hb r0) hb op P σ' dd) (hH : Hdr n i g) (e : hb = h1 ++ (hc ++ h2) ++ bufG g) {y : BitVec 64}
    (hy : InRegions (h1 ++ (hc ++ h2)) y) : ¬ InRange (g 40) 32 y := fun h ↦ by
  refine live_apart (r := r0) H.apart ?_ hy (hH.part h)
  have := H.live
  rwa [e] at this

theorem opIn_elem (hH : Hdr n i g) (e : hb = h1 ++ h2 ++ bufG g) : OpIn hb [(g 40, 32)] := by
  refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at hr
  subst hr
  exact ⟨Nat.succ_pos 31, hH.elem.2.2.2, fun y hy ↦ e ▸ inRegions_append.mpr (.inr (hH.part hy))⟩

/-- **The head's element opens.** -/
theorem open_step (C : (pm rt S σ m hb r0).Ok)
    (hA : AtO (pm rt S σ m hb r0) k 5 [1] c38 (fun _ ↦ hb) (HeadP base hb xs c ys h1 h2) g st) :
    ∃ hc h2' w1 w2 w3, UsizeAt st.data.dmem (off (g 40) 8) w1.toNat ∧ UsizeAt st.data.dmem (off (g 40) 16) w2.toNat ∧
      UsizeAt st.data.dmem (off (g 40) 24) w3.toNat ∧ ∃ w0, UsizeAt st.data.dmem (g 40) w0.toNat ∧
      AtO (pm rt S σ m hb r0) k 5 [1] g38 (fun _ ↦ hb)
        (fun g d ↦ OpenP base hb xs ys h1 hc h2' g d ∧ WOk c w0 w1 w2 w3 hc d) g st := by
  obtain ⟨-, σ1, H⟩ := hA.p
  obtain ⟨e1, e2, e3, hc, h2', rfl, e4, e5⟩ := H.box _ fun _ _ _ ↦ rfl
  have hw : ∀ o, o + 8 ≤ 32 → ∃ w : BitVec 64, UsizeAt st.data.dmem (off (g 40) o) w.toNat := fun o ho ↦ by
    refine word_exists fun i hi ↦ ?_
    have hx : InRegions hb (off (g 40) o + BitVec.ofNat 64 i) := by
      refine e2 ▸ inRegions_append.mpr (.inr (e1.part ?_))
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_base (by omega)
    exact (H.block_byte hx).1
  obtain ⟨w0, hw0⟩ := hw 0 (by decide)
  obtain ⟨w1, hw1⟩ := hw 8 (by decide)
  obtain ⟨w2, hw2⟩ := hw 16 (by decide)
  obtain ⟨w3, hw3⟩ := hw 24 (by decide)
  rw [show off (g 40) 0 = g 40 from BitVec.add_zero _] at hw0
  refine ⟨hc, h2', w1, w2, w3, hw1, hw2, hw3, w0, hw0, ?_⟩
  have hk := ckO
  rw [Bool.and_eq_true] at hk
  refine AtO.edge (B := g38) (σs := []) C hA hA.m hA.pc hk.1 hk.2 fun σ' H' ↦ ?_
  have hop : blks 5 g38 (gOf [] (c38.envAt k g st.data)) = [(g 40, 32)] := rfl
  rw [hop]
  have hM : OpenP base hb xs ys h1 hc h2' g st.data.dmem := ⟨e1, e2, e3, e5⟩
  refine H'.move .rfl (opIn_elem e1 e2) fun d hd ↦ ?_
  have hsub : ∀ y, InRegions (h1 ++ (hc ++ h2')) y → d.get? y = st.data.dmem.get? y := fun y hy ↦
    hd y (e2 ▸ inRegions_append.mpr (.inl hy)) fun h ↦ heap_apart H e1 e2 hy (inRegions_one.mp h)
  refine ⟨hM.move (fun y hy hn ↦ hd y ?_ fun h ↦ hn (inRegions_one.mp h)) fun y hy ↦ heap_apart H e1 e2 ?_,
    (wOk_read e4 hw0 hw1 hw2 hw3).move fun y hy ↦ hsub y ?_⟩
  · rw [e2]
    simp only [inRegions_append] at hy ⊢
    tauto
  · simp only [inRegions_append] at hy ⊢
    tauto
  · simp only [inRegions_append]
    exact .inr (.inl hy)

/-- **From the head to the tag's arm** `B`, at the leaf `Sy`. -/
theorem to_arm {t : Nat} {B : Cut2} {Sy : SState} {w0 w1 w2 w3 : BitVec 64} {st1 : MachineState}
    (C : (pm rt S σ m hb r0).Ok) (hck : jumpCk t B Sy = true)
    (hA : AtO (pm rt S σ m hb r0) k 5 [1] (h38 t) (fun _ ↦ hb)
      (fun g d ↦ OpenP base hb xs ys h1 hc h2 g d ∧ WOk c w0 w1 w2 w3 hc d) g st)
    (hb0 : blks 5 (h38 t) g = [(g 40, 32)]) (hbB : ∀ g, blks 5 B g = [(g 40, 32)])
    (ht : w0.toNat = t) (u1 : UsizeAt st.data.dmem (off (g 40) 8) w1.toNat)
    (u2 : UsizeAt st.data.dmem (off (g 40) 16) w2.toNat) (u3 : UsizeAt st.data.dmem (off (g 40) 24) w3.toNat)
    (hm : Match ((h38 t).envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i)) :
    ∃ g', AtO (pm rt S σ m hb r0) k 5 [1] B (fun _ ↦ hb) (ArmP base hb xs c ys h1 hc h2) g' st1 := by
  rw [jumpCk, Bool.and_eq_true] at hck
  refine ⟨_, AtO.edge (B := B) (σs := σJ t) C hA hm hpc hck.1 hck.2 fun σ' H ↦ ?_⟩
  have hr5 : ((h38 t).regions g)[5]? = some (g 40, 32) := rfl
  have hbs : ((h38 t).envAt k g st.data).base 5 = g 40 := Env.base_eq (env := (h38 t).envAt k g st.data) hr5
  have hg40 : gOf (σJ t) ((h38 t).envAt k g st.data) 40 = g 40 := rfl
  rw [hbB, hg40, ← hb0]
  refine H.move .rfl H.opn fun d hd ↦ ?_
  obtain ⟨hM, hW⟩ := H.box d hd
  refine ⟨hM, ?_, ?_⟩
  · show ((h38 t).envAt k g st.data).base 5 + BitVec.ofInt 64 32 = off (g 40) 32
    rw [hbs]
    rfl
  · have l1 : (Sym.load 5 8 8).eval ((h38 t).envAt k g st.data) = w1 := BitVec.eq_of_toNat_eq (load_of hbs u1)
    have l2 : (Sym.load 5 16 8).eval ((h38 t).envAt k g st.data) = w2 := BitVec.eq_of_toNat_eq (load_of hbs u2)
    have l3 : (Sym.load 5 24 8).eval ((h38 t).envAt k g st.data) = w3 := BitVec.eq_of_toNat_eq (load_of hbs u3)
    have l0 : (Sym.lit t).eval ((h38 t).envAt k g st.data) = w0 := by
      show BitVec.ofNat 64 t = w0
      rw [← ht, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    show WOk c ((Sym.lit t).eval _) ((Sym.load 5 8 8).eval _) ((Sym.load 5 16 8).eval _) ((Sym.load 5 24 8).eval _) hc d
    rw [l0, l1, l2, l3]
    exact hW

/-- **An arm's end**: the element's words written, to the loop's end or to its head. -/
theorem next_step {A : Cut2} {S79 S38 : SState} {v1 v2 v3 : Sym} {PA : (Nat → BitVec 64) → DataMem → Prop}
    (hp : Placed code k) (C : (pm rt S σ m hb r0).Ok) (hck : nextCk A S79 S38 v1 v2 v3 = true)
    (w : run code J [38, 79] A.i A.S = some
      [⟨[(.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.var 41)) (.lit 0), true)], S79, .at 79⟩,
        ⟨[(.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.var 41)) (.lit 0), false)], S38, .at 38⟩])
    (hA : AtO (pm rt S σ m hb r0) k 5 [1] A (fun _ ↦ hb) PA g st) (hr5 : (A.regions g)[5]? = some (g 40, 32))
    (hPA : ∀ d, PA g d → OpenP base hb xs ys h1 hc h2 g d ∧ g 47 = off (g 40) 32 ∧
      WOk (offsetCoord base c) (g 48) (v1.eval (A.envAt k g st.data)) (v2.eval (A.envAt k g st.data))
        (v3.eval (A.envAt k g st.data)) hc d) :
    Eventually (step1 Host.exe) (fun st1 ↦ (ys = [] ∧ ∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c79 (fun _ ↦ hb)
        (EndP base hb (xs ++ [c])) g' st1) ∨
      ∃ c' ys', ys = c' :: ys' ∧ ∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c38 (fun _ ↦ hb)
        (HeadP base hb (xs ++ [c]) c' ys' (h1 ++ hc) h2) g' st1) st := by
  simp only [nextCk, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hck
  obtain ⟨-, σ0, H0⟩ := hA.p
  obtain ⟨⟨e1, e2, e3, e4⟩, e47, eW⟩ := hPA _ (H0.box _ fun _ _ _ ↦ rfl)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := e1
  -- the elements after the leaf's writes, in each memory that agrees with it on the blocks
  have key : ∀ {Sy : SState} {st1 : MachineState} {σ' : RtState} {d : DataMem}, wordsCk A Sy v1 v2 v3 = true →
      Match (A.envAt k g st.data) Sy st1.data → HeldO (pm rt S σ m hb r0) hb (blks 5 A g) (PA g) σ' st1.data →
      (∀ a, InRegions hb a → ¬ InRegions [] a → d.get? a = st1.data.dmem.get? a) →
      ArrAt CoordE 32 d (g 31) ((xs ++ [c]).map (offsetCoord base)) (h1 ++ hc) ∧
        ArrAt CoordE 32 d (off (g 40) 32) ys h2 := fun {Sy st1 σ' d} hw hm H hd ↦ by
    obtain ⟨⟨f1, f2, f3, f4⟩, -, fW⟩ := hPA d (H.box d fun a ha _ ↦ hd a ha inRegions_nil)
    have hs : Same st1.data.dmem d (g 40) (g 40) 32 := fun j hj ↦
      hd _ (e2 ▸ inRegions_append.mpr (.inr (f1.part (inRange_base hj)))) inRegions_nil
    have W : ∀ o v, (⟨5, o, 8, v⟩ : Write) ∈ ([⟨5, 0, 8, .var 48⟩, ⟨5, 8, 8, v1⟩, ⟨5, 16, 8, v2⟩, ⟨5, 24, 8, v3⟩] :
        List Write) → o + 8 ≤ 32 → UsizeAt d (off (g 40) o) (v.eval (A.envAt k g st.data)).toNat := fun o v h ho ↦
      (hs.shift ho).usize (by decide) (leafWord (st := st) hm (List.all_eq_true.mp hw _ h) hr5)
    have W0 := W 0 (.var 48) (by simp) (by decide)
    rw [show off (g 40) 0 = g 40 from BitVec.add_zero _] at W0
    refine ⟨?_, f4⟩
    rw [List.map_append]
    refine arrAt_append.mpr ⟨h1, hc, rfl, f3, ?_⟩
    rw [List.length_map, ← f1.2.2.2.1]
    exact arrAt_one (wOk_write fW W0 (W 8 v1 (by simp) (by decide)) (W 16 v2 (by simp) (by decide))
      (W 24 v3 (by simp) (by decide)))
  have h41 : (Sym.eval (A.envAt k g st.data) (.bin .add .W64 (.lit 18446744073709551584) (.var 41))).toNat =
      32 * ys.length := by
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 41)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, b5]
    omega
  have hz : ∀ {b : Bool}, SBool.eval (A.envAt k g st.data)
      (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.var 41)) (.lit 0)) = b → (b = true ↔ ys = []) :=
    fun {b} h ↦ by
    have hi : (BitVec.ofNat 64 0 : BitVec 64) = 0 := rfl
    simp only [SBool.eval, CmpOp.apply, low_W64] at h
    rw [← h, beq_iff_eq, show Sym.eval (A.envAt k g st.data) (.lit 0) = 0#64 from rfl, ← BitVec.toNat_inj, h41]
    rw [← List.length_eq_zero_iff]
    simp
  refine At2.walk hp hA (cuts := [38, 79]) (jt := J) w ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ (.inl ⟨(hz hc0.1).mp rfl, _,
        AtO.edge (B := c79) (σs := [(34, .var 33)]) C hA hm hpc k1 k2 fun σ' H ↦ ?_⟩),
      fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  · refine H.move .rfl opIn_nil fun d hd ↦ ?_
    obtain ⟨q1, q2⟩ := key k5 hm H hd
    have hy : ys = [] := (hz hc0.1).mp rfl
    subst hy
    have q2 : h2 = [] := q2
    subst q2
    have hl : ((xs ++ [c]).map (offsetCoord base)).length = xs.length + ([] : List Coord).length + 1 := by simp
    refine ⟨⟨hl ▸ b1, h1 ++ hc, ?_, q1⟩, ?_, ?_⟩
    · rw [e2, List.append_nil]
      rfl
    · show g 33 = off (g 31) _
      rw [b3]
      simp
    · show (g 31).toNat + 32 * _ < _
      have := b1.1
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega
  · have hne : ys ≠ [] := fun h ↦ Bool.noConfusion ((hz hc0.1).mpr h)
    obtain ⟨c', ys', rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨c', ys', rfl, _, AtO.edge (B := c38) (σs := σN v2 v3) C hA hm hpc k3 k4 fun σ' H ↦ ?_⟩
    refine H.move .rfl opIn_nil fun d hd ↦ ?_
    obtain ⟨q1, q2⟩ := key k6 hm H hd
    have hl : (xs ++ [c]).length + ys'.length + 1 = xs.length + (c' :: ys').length + 1 := by simp; omega
    refine ⟨⟨hl ▸ b1, b2, ?_, ?_, ?_, ?_⟩, ?_, q1, ?_⟩
    · show g 33 = _
      rw [b3, hl]
      rfl
    · show g 47 = off (g 31) _
      rw [e47, b4, off_off]
      simp [Nat.mul_add]
    · show (Sym.eval (A.envAt k g st.data) (.bin .add .W64 (.lit 18446744073709551584) (.var 41))).toNat = _
      rw [h41]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [e2]
      simp only [List.append_assoc]
      rfl
    · show ArrAt CoordE 32 d (g 47) _ _
      rw [e47]
      exact q2

end

#guard_axioms open_step
#guard_axioms to_arm
#guard_axioms next_step

end ProverAsm.Bus.X64.LayoutOf.Fn.Off
