module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Rules
import ProverAsm.Heavy

/-!
# The loops of the drops, over names and over tuples of forms

- `names_loop`: a loop that frees the buffer of each `String` of a `Vec<String>`; two functions have it;
- `rows_loop`: a loop that drops each `Vec<Form>` of a `Vec<Vec<Form>>`: a call of `drop_glue::<[Form]>` on its forms,
  then the `free` of its buffer.

Both go from the loop's head with a first element to the loop's end. `W` is what the ghosts below 40 say, which a loop
does not change; `T` is a fact of the blocks `rest`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (Buf StringAt dropFormsLabel)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks off_off inRegions_append inRegions_one inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut)
open ProverAsm.Model.Layout.Verifier (FormRs)

@[expose] public section

/-- A fact of the ghosts below 40. -/
def Low (W : (Nat → BitVec 64) → Prop) : Prop := ∀ g g' : Nat → BitVec 64, (∀ j < 40, g' j = g j) → W g → W g'

/-- The names: the element's address, from the register that is 8 past it. -/
def σname : List (Nat × Sym) := [(40, .bin .sub .W64 (.var 49) (.lit 8))]

/-- The next name. -/
def σnext : List (Nat × Sym) := [(49, .ptr 3 32), (41, dec 41)]

/-- The words of a tuple's `Vec`. -/
def σrow : List (Nat × Sym) := [(42, .load 3 0 8), (43, .load 3 8 8)]

/-- The next tuple. -/
def σrows : List (Nat × Sym) := [(40, .ptr 3 24), (41, dec 41)]

/-- The check of the call on a tuple's forms. -/
def rowCk (code : List Directive) (cuts : List Nat) (F : Nat) (wr : List Nat) (O Af : Cut2) : Bool :=
  match run code (jumpTable code) cuts (lrn O 3 [0]).i (lrn O 3 [0]).S with
  | some [⟨[], S0, .call l i⟩] =>
    decide (l = dropFormsLabel ∧ i = Af.i ∧ O.ret = Af.i ∧ S0.reg .rdi = some (.load 3 8 8) ∧
      S0.reg .rsi = some (.load 3 16 8)) && goOk F 3 wr (lrn O 3 [0]) Af σrow S0
  | _ => false

end

public section

variable [Host] {z : Pm} {code : List Directive} {cuts : List Nat} {k Sr cap : Nat} {wr : List Nat}
  {C O Af Fr E : Cut2} {W : (Nat → BitVec 64) → Prop} {T : DataMem → Prop} {rest : List Blk} {p : BitVec 64}

/-- The ghosts of a round's end. -/
theorem low_gOf {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {σ : List (Nat × Sym)} (hW : Low W) (h : W g)
    (hσ : ∀ q ∈ σ, 40 ≤ q.1) : W (gOf σ (A.envAt k g d)) := by
  refine hW g _ (fun j hj ↦ gOf_cut (List.lookup_eq_none_iff.mpr fun q hq ↦ ?_)) h
  have := hσ q hq
  have : j ≠ q.1 := by omega
  simpa using this

theorem base_of {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (h : blks 3 A g = [(g 40, 24)]) :
    (A.envAt k g d).base 3 = g 40 := by
  refine Env.base_eq (env := A.envAt k g d) (n := 24) ?_
  have h1 : ((A.regions g).drop 3)[0]? = some (g 40, 24) := by
    rw [show (A.regions g).drop 3 = _ from h]
    rfl
  rwa [List.getElem?_drop, Nat.add_zero] at h1

omit [Host] in
/-- An open element is a part of its buffer. -/
theorem el_in {i : Nat} (hi : i < cap) (hlt : p.toNat + 24 * cap < 2 ^ 64) {a : BitVec 64}
    (ha : InRange (off p (24 * i)) 24 a) : InRegions (bufB p 24 cap) a := by
  have he : (off p (24 * i)).toNat = p.toNat + 24 * i := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨_, mem_bufB (by omega), ?_⟩
  rw [NativeRustcX64.Sym.inRange_iff (by omega), he] at ha
  show InRange p (24 * cap) a
  exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)

/-- **A round of a loop over names.** -/
theorem names_step (hp : Placed code k) (hz : z.Ok) (hfree : FreeSpec z.rt Sr) (hSr : Sr + z.F ≤ z.S) (hW : Low W)
    (ck1 : toOk z.F 3 wr C O σname C.S = true)
    (ck2 : roundCk code cuts z.F 3 wr O Fr E C σnext (.load 3 0 8) (.load 3 8 8) = true) (hi : C.i = O.i)
    (hO : ∀ g, blks 3 O g = [(g 40, 24)]) (hF : ∀ g, blks 3 Fr g = [(g 40, 24)]) (hE : ∀ g, blks 3 E g = [])
    (hC : ∀ g, blks 3 C g = []) (lT : Loc rest [] T) {xs : List String} {x : String} {i : Nat} {h : List Blk}
    {g : Nat → BitVec 64} {st : MachineState} (hic : i + 1 + xs.length ≤ cap)
    (hA : AtO z k 3 wr C (fun _ ↦ h ++ (bufB p 24 cap ++ rest))
      (fun g d ↦ (W g ∧ g 49 = off p (24 * i + 8) ∧ (g 41).toNat = xs.length + 1) ∧
        (ArrAt StrE 24 d (off p (24 * i)) (x :: xs) h ∧ T d)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ h2 g',
      (xs.length = 0 ∧ AtO z k 3 wr E (fun _ ↦ h2 ++ (bufB p 24 cap ++ rest))
        (fun g d ↦ W g ∧ (ArrAt StrE 24 d (off p (24 * (i + 1))) xs h2 ∧ T d)) g' st2) ∨
      (xs.length ≠ 0 ∧ AtO z k 3 wr C (fun _ ↦ h2 ++ (bufB p 24 cap ++ rest))
        (fun g d ↦ (W g ∧ g 49 = off p (24 * (i + 1) + 8) ∧ (g 41).toNat = xs.length) ∧
          (ArrAt StrE 24 d (off p (24 * (i + 1))) xs h2 ∧ T d)) g' st2)) st := by
  obtain ⟨⟨hWg, h49, h41⟩, ⟨ha, h2, e1, ⟨b, hs, e2⟩, h3⟩, hT⟩ := AtO.fact hA
  subst e1 e2
  have h40 : gOf σname (C.envAt k g st.data) 40 = off p (24 * i) := by
    refine (gOf_some rfl).trans ?_
    show BinOp.apply .sub .W64 (g 49) (BitVec.ofNat 64 8) = _
    rw [h49]
    show ext .W64 (low .W64 _ - low .W64 _) = _
    rw [low_W64, low_W64, ext_W64, off, off, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have h41' : gOf σname (C.envAt k g st.data) 41 = g 41 := gOf_cut rfl
  obtain ⟨hB, hL⟩ := open_arr (G' := fun g ↦ W g ∧ g 40 = off p (24 * i) ∧ (g 41).toNat = xs.length + 1)
    (Q1 := fun _ ↦ True) strE_movable hz hA ck1 hi hO hic h40 ⟨low_gOf hW hWg (by decide), h40, by rw [h41']; exact h41⟩
    trivial loc_true h3 hT lT
  have hb3 := base_of (k := k) (d := st.data) (hO (gOf σname (C.envAt k g st.data)))
  rw [h40] at hb3
  obtain ⟨-, σ', H⟩ := hB.p
  have hlt : p.toNat + 24 * cap < 2 ^ 64 := (H.apart.2.2 _ (H.block (b := (p, 24 * cap)) (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ (mem_bufB (by omega))))))).2.2.2.2.2
  refine (round_end (G := fun g ↦ W g ∧ g 40 = off p (24 * i) ∧ (g 41).toNat = xs.length + 1)
    (Q := fun d ↦ ArrAt StrE 24 d (off p (24 * (i + 1))) xs h2 ∧ T d)
    (G' := fun g ↦ W g ∧ g 49 = off p (24 * (i + 1) + 8) ∧ (g 41).toNat = xs.length)
    (q := b.ptr) (s := 1) (c := b.cap) hp hz hfree hSr ck2 (AtO.wk hB fun _ h ↦ ⟨h.1, h.2.2⟩) hO hF hE hC
    (load_of (o := 0) hb3 (by rw [show off (off p (24 * i)) 0 = _ from BitVec.add_zero _]; exact hs.1))
    (BitVec.eq_of_toNat_eq (load_of (o := 8) hb3 hs.2.1)) (fun g hg ↦ hg.2)
    (fun a ha ↦ inRegions_append.mpr (.inr (inRegions_append.mpr (.inl (el_in (by omega) hlt ha))))) hL
    fun A g d _ hg hb ↦ ⟨low_gOf hW hg.1 (by decide), ?_, ?_⟩).mono fun st2 h ↦ ?_
  · refine (gOf_some rfl).trans ?_
    show (A.envAt k g d).base 3 + BitVec.ofInt 64 32 = _
    rw [hb, hg.2.1, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl]
    show off (off p (24 * i)) 32 = _
    rw [off_off]
    rfl
  · rw [gOf_some (v := dec 41) rfl]
    exact dec_nat hg.2.2
  · exact ⟨h2, h.elim (fun ⟨h0, g', h⟩ ↦ ⟨g', .inl ⟨h0, AtO.wk h fun _ h ↦ ⟨h.1.1, h.2⟩⟩⟩)
      fun ⟨h0, g', h⟩ ↦ ⟨g', .inr ⟨h0, h⟩⟩⟩

/-- **A loop over names.** -/
theorem names_loop (hp : Placed code k) (hz : z.Ok) (hfree : FreeSpec z.rt Sr) (hSr : Sr + z.F ≤ z.S) (hW : Low W)
    (ck1 : toOk z.F 3 wr C O σname C.S = true)
    (ck2 : roundCk code cuts z.F 3 wr O Fr E C σnext (.load 3 0 8) (.load 3 8 8) = true) (hi : C.i = O.i)
    (hO : ∀ g, blks 3 O g = [(g 40, 24)]) (hF : ∀ g, blks 3 Fr g = [(g 40, 24)]) (hE : ∀ g, blks 3 E g = [])
    (hC : ∀ g, blks 3 C g = []) (lT : Loc rest [] T) (xs : List String) :
    ∀ (x : String) (i : Nat) (h : List Blk) {g : Nat → BitVec 64} {st : MachineState}, i + 1 + xs.length ≤ cap →
      AtO z k 3 wr C (fun _ ↦ h ++ (bufB p 24 cap ++ rest))
        (fun g d ↦ (W g ∧ g 49 = off p (24 * i + 8) ∧ (g 41).toNat = xs.length + 1) ∧
          (ArrAt StrE 24 d (off p (24 * i)) (x :: xs) h ∧ T d)) g st →
      Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtO z k 3 wr E (fun _ ↦ bufB p 24 cap ++ rest)
        (fun g d ↦ W g ∧ T d) g' st2) st := by
  induction xs with
  | nil =>
    intro x i h g st hic hA
    refine (names_step hp hz hfree hSr hW ck1 ck2 hi hO hF hE hC lT hic hA).mono fun st2 ⟨h2, g', h⟩ ↦ ?_
    obtain ⟨-, h⟩ := h.resolve_right fun h ↦ h.1 rfl
    have h0 : h2 = [] := (AtO.fact h).2.1
    subst h0
    exact ⟨g', AtO.wk h fun _ h ↦ ⟨h.1, h.2.2⟩⟩
  | cons x' xs ih =>
    intro x i h g st hic hA
    refine Eventually.bind (names_step hp hz hfree hSr hW ck1 ck2 hi hO hF hE hC lT hic hA) fun st2 ⟨h2, g', h⟩ ↦ ?_
    obtain ⟨-, h⟩ := h.resolve_left fun h ↦ Nat.succ_ne_zero _ h.1
    exact ih x' (i + 1) h2 (by rw [List.length_cons] at hic; omega) h

/-- **`drop_glue::<[Form]>`** with its precondition as `ArrAt`. -/
theorem formsArr {Stp : MachineState → Prop} {rt : Runtime} {S : Nat}
    (hp : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (fs : List FormRs) (hb : List Blk) :
    CTo Stp rt S dropFormsLabel (fun m ↦ [(reg m .rdi, 24 * fs.length)]) (fun _ ↦ []) hb
      (fun _ m ↦ (reg m .rsi).toNat = fs.length ∧ ArrAt FormE 24 m.dmem (reg m .rdi) fs hb)
      fun _ came _ ↦ came = [] := by
  intro σ m ⟨hc, h1, h2⟩
  obtain ⟨ns, rfl, n1, n2⟩ := forms_of_arr h2
  exact formsTo hp hfree hSr fs ns σ m ⟨hc, h1, n1, n2⟩

/-- **A round of a loop over tuples of forms**, for a tuple that is not empty. -/
theorem rows_step {Stp : MachineState → Prop} {k2 : Nat}
    (hp2 : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k2) (hp : Placed code k) (hz : z.Ok)
    (hfree : FreeSpec z.rt Sr) (hSr : Sr + 80 + z.F ≤ z.S) (hW : Low W) (ck1 : toOk z.F 3 wr C O [] C.S = true)
    (ck0 : rowCk code cuts z.F wr O Af = true)
    (ck2 : roundCk code cuts z.F 3 wr Af Fr E C σrows (.var 42) (.var 43) = true) (hi : C.i = O.i)
    (hO : ∀ g, blks 3 O g = [(g 40, 24)]) (hAf : ∀ g, blks 3 Af g = [(g 40, 24)])
    (hF : ∀ g, blks 3 Fr g = [(g 40, 24)]) (hE : ∀ g, blks 3 E g = []) (hC : ∀ g, blks 3 C g = [])
    (lT : Loc rest [] T) {xs : List (List FormRs)} {x : List FormRs} {i : Nat} {h : List Blk} {g : Nat → BitVec 64}
    {st : MachineState} (hic : i + 1 + xs.length ≤ cap) (hx0 : x.length ≠ 0)
    (hA : AtO z k 3 wr C (fun _ ↦ h ++ (bufB p 24 cap ++ rest))
      (fun g d ↦ (W g ∧ g 40 = off p (24 * i) ∧ (g 41).toNat = xs.length + 1) ∧
        (ArrAt RowE 24 d (off p (24 * i)) (x :: xs) h ∧ T d)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ h2 g',
      (xs.length = 0 ∧ AtO z k 3 wr E (fun _ ↦ h2 ++ (bufB p 24 cap ++ rest))
        (fun g d ↦ W g ∧ (ArrAt RowE 24 d (off p (24 * (i + 1))) xs h2 ∧ T d)) g' st2) ∨
      (xs.length ≠ 0 ∧ AtO z k 3 wr C (fun _ ↦ h2 ++ (bufB p 24 cap ++ rest))
        (fun g d ↦ (W g ∧ g 40 = off p (24 * (i + 1)) ∧ (g 41).toNat = xs.length) ∧
          (ArrAt RowE 24 d (off p (24 * (i + 1))) xs h2 ∧ T d)) g' st2)) ∨ Stp st2) st := by
  unfold rowCk at ck0
  split at ck0
  swap
  · cases ck0
  rename_i S0 l j hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ck0
  obtain ⟨⟨rfl, rfl, hret, r1, r2⟩, ck0⟩ := ck0
  obtain ⟨⟨hWg, h40, h41⟩, ⟨ha, h2, e1, ⟨cap', p', ⟨w0, w8, w16⟩, hok, hf, e2, h4⟩, h3⟩, hT⟩ := AtO.fact hA
  subst e1 e2
  have hg0 : gOf [] (C.envAt k g st.data) = g := gOf_nil
  have hc' : 0 < cap' := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hx0) hok.1
  obtain ⟨hB, hL⟩ := open_arr (G' := fun g ↦ W g ∧ g 40 = off p (24 * i) ∧ (g 41).toNat = xs.length + 1)
    (Q1 := fun d ↦ ArrAt FormE 24 d p' x hf) rowE_movable hz hA ck1 hi hO hic (by rw [hg0]; exact h40)
    (by rw [hg0]; exact ⟨hWg, h40, h41⟩) h4 (loc_arr0 formE_movable hok.1) h3 hT lT
  rw [hg0, List.append_assoc] at hB
  have hb3 : (O.envAt k g st.data).base 3 = off p (24 * i) := (base_of (hO g)).trans h40
  have hreg : (O.regions g)[3]? = some (g 40, 24) := by
    have h1 : ((O.regions g).drop 3)[0]? = some (g 40, 24) := by
      rw [show (O.regions g).drop 3 = _ from hO g]
      rfl
    rwa [List.getElem?_drop, Nat.add_zero] at h1
  have hB := AtO.lrn hB 3 [0] hreg (by decide)
  have l0 := load_of (o := 0) hb3 (by rw [show off (off p (24 * i)) 0 = _ from BitVec.add_zero _]; exact w0)
  have l8 := BitVec.eq_of_toNat_eq (load_of (o := 8) hb3 w8)
  have l16 := load_of (o := 16) hb3 w16
  obtain ⟨-, σ', H⟩ := hB.p
  have hlt : p.toNat + 24 * cap < 2 ^ 64 := (H.apart.2.2 _ (H.block (b := (p, 24 * cap)) (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (mem_bufB (by omega)))))))).2.2.2.2.2
  have hlt' : p'.toNat + 24 * cap' < 2 ^ 64 := (H.apart.2.2 _ (H.block (b := (p', 24 * cap')) (List.mem_append_right _
    (List.mem_append_left _ (mem_bufB hc'))))).2.2.2.2.2
  have hel : ∀ a, InRange (off p (24 * i)) 24 a → InRegions (h2 ++ (bufB p 24 cap ++ rest)) a := fun a ha ↦
    inRegions_append.mpr (.inr (inRegions_append.mpr (.inl (el_in (by omega) hlt ha))))
  have hbl : blks 3 (lrn O 3 [0]) g = [(off p (24 * i), 24)] := (hO g).trans (by rw [h40])
  refine At2.walk hp hB (cuts := cuts) (jt := jumpTable code) hw
    ⟨congrArg (fun x ↦ (Host.addrOf (k + x)).toBitVec) hret, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hdi : reg st1.data .rdi = p' := (hm.regs .rdi _ r1).trans l8
  have hsi : (reg st1.data .rsi).toNat = x.length := (congrArg BitVec.toNat (hm.regs .rsi _ r2)).trans l16
  refine Eventually.bind (go_call (Stp := Stp) (B := Af) (Sr := Sr + 80)
    (G' := fun g ↦ (W g ∧ g 40 = off p (24 * i) ∧ (g 41).toNat = xs.length + 1) ∧ (g 42).toNat = cap' ∧ g 43 = p')
    hz hB hm hpc (formsArr hp2 hfree (Nat.le_refl _) x hf) ck0 hSr (fun b hb ↦ ?_) (List.pairwise_singleton _ _)
    (fun _ H ↦ ⟨hsi, by rw [hdi]; exact (H.box _ fun _ _ _ ↦ rfl).2.1⟩) (fun a ha ↦ ?_) ?_
    ⟨⟨low_gOf hW hWg (by decide), ?_, ?_⟩, ?_, ?_⟩) fun st2 h ↦ ?_
  · rw [List.mem_singleton] at hb
    subst hb
    rw [hdi]
    have := hok.1
    refine ⟨by show 0 < 24 * x.length; omega, by show p'.toNat + 24 * x.length ≤ 2 ^ 64; omega, fun a ha ↦
      Or.inr (inRegions_append.mpr (.inl ⟨_, mem_bufB hc', ?_⟩))⟩
    have ha : InRange p' (24 * x.length) a := ha
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at ha
    show InRange p' (24 * cap') a
    exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
  · rw [hbl] at ha
    exact inRegions_append.mpr (.inr (hel a (inRegions_one.mp ha)))
  · rw [hbl]
    exact hL.sub fun a h ↦ inRegions_append.mpr (.inr h)
  · exact (gOf_cut rfl).trans h40
  · exact (congrArg BitVec.toNat (gOf_cut rfl)).trans h41
  · exact (congrArg BitVec.toNat (gOf_some rfl)).trans l0
  · exact (gOf_some rfl).trans l8
  rcases h with ⟨g2, hD⟩ | h
  swap
  · exact .done _ (.inr h)
  obtain ⟨-, g42, g43⟩ := (AtO.fact hD).1
  refine (round_end (G' := fun g ↦ W g ∧ g 40 = off p (24 * (i + 1)) ∧ (g 41).toNat = xs.length)
    (q := p') (s := 24) (c := cap') hp hz hfree (by omega) ck2 hD hAf hF hE hC g42 g43 (fun g hg ↦ hg.1.2) hel hL
    fun A g d _ hg hb ↦ ⟨low_gOf hW hg.1.1 (by decide), ?_, ?_⟩).mono fun st2 h ↦ ?_
  · refine (gOf_some rfl).trans ?_
    show (A.envAt k g d).base 3 + BitVec.ofInt 64 24 = _
    rw [hb, hg.1.2.1, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl]
    show off (off p (24 * i)) 24 = _
    rw [off_off, Nat.mul_succ]
  · rw [gOf_some (v := dec 41) rfl]
    exact dec_nat hg.1.2.2
  · exact .inl ⟨h2, h.elim (fun ⟨h0, g', h⟩ ↦ ⟨g', .inl ⟨h0, AtO.wk h fun _ h ↦ ⟨h.1.1.1, h.2⟩⟩⟩)
      fun ⟨h0, g', h⟩ ↦ ⟨g', .inr ⟨h0, h⟩⟩⟩

/-- **A loop over tuples of forms**, none of them empty. -/
theorem rows_loop {Stp : MachineState → Prop} {k2 : Nat}
    (hp2 : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k2) (hp : Placed code k) (hz : z.Ok)
    (hfree : FreeSpec z.rt Sr) (hSr : Sr + 80 + z.F ≤ z.S) (hW : Low W) (ck1 : toOk z.F 3 wr C O [] C.S = true)
    (ck0 : rowCk code cuts z.F wr O Af = true)
    (ck2 : roundCk code cuts z.F 3 wr Af Fr E C σrows (.var 42) (.var 43) = true) (hi : C.i = O.i)
    (hO : ∀ g, blks 3 O g = [(g 40, 24)]) (hAf : ∀ g, blks 3 Af g = [(g 40, 24)])
    (hF : ∀ g, blks 3 Fr g = [(g 40, 24)]) (hE : ∀ g, blks 3 E g = []) (hC : ∀ g, blks 3 C g = [])
    (lT : Loc rest [] T) (xs : List (List FormRs)) :
    ∀ (x : List FormRs) (i : Nat) (h : List Blk) {g : Nat → BitVec 64} {st : MachineState}, i + 1 + xs.length ≤ cap →
      (∀ r ∈ x :: xs, r.length ≠ 0) →
      AtO z k 3 wr C (fun _ ↦ h ++ (bufB p 24 cap ++ rest))
        (fun g d ↦ (W g ∧ g 40 = off p (24 * i) ∧ (g 41).toNat = xs.length + 1) ∧
          (ArrAt RowE 24 d (off p (24 * i)) (x :: xs) h ∧ T d)) g st →
      Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k 3 wr E (fun _ ↦ bufB p 24 cap ++ rest)
        (fun g d ↦ W g ∧ T d) g' st2) ∨ Stp st2) st := by
  induction xs with
  | nil =>
    intro x i h g st hic hne hA
    refine (rows_step hp2 hp hz hfree hSr hW ck1 ck0 ck2 hi hO hAf hF hE hC lT hic (hne x List.mem_cons_self) hA).mono
      fun st2 h ↦ h.imp_left fun ⟨h2, g', h⟩ ↦ ?_
    obtain ⟨-, h⟩ := h.resolve_right fun h ↦ h.1 rfl
    have h0 : h2 = [] := (AtO.fact h).2.1
    subst h0
    exact ⟨g', AtO.wk h fun _ h ↦ ⟨h.1, h.2.2⟩⟩
  | cons x' xs ih =>
    intro x i h g st hic hne hA
    refine Eventually.bind (rows_step (Stp := Stp) hp2 hp hz hfree hSr hW ck1 ck0 ck2 hi hO hAf hF hE hC lT hic
      (hne x List.mem_cons_self) hA) fun st2 h ↦ ?_
    rcases h with ⟨h2, g', h⟩ | h
    · obtain ⟨-, h⟩ := h.resolve_left fun h ↦ Nat.succ_ne_zero _ h.1
      exact ih x' (i + 1) h2 (by rw [List.length_cons] at hic; omega) (fun r hr ↦ hne r (List.mem_cons_of_mem _ hr)) h
    · exact .done _ (.inr h)

end

#guard_axioms names_loop
#guard_axioms rows_loop

end ProverAsm.Bus.X64.LayoutOf.Tail
