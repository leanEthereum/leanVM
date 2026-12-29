module

public import ProverAsm.Bus.X64.LayoutOf.Fn.OffCoords
import ProverAsm.Heavy

/-!
# `offset_coords` meets its contract

`offTo`: `OffTo Stp rt S h` from the placed code of `offset_coords` and of its iterator's drop, by induction on the
height
`h` of the coordinates: the function calls itself on a `sum`'s coordinates. Each level uses 176 bytes of stack. The
function has no stop of its own.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn.Off

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks SpecTo live_apart inRegions_append inRegions_perm inRegions_one
  inRegions_nil Same leafWord off_off null_test)
open ProverX64V3Clmul.Witness (LayoutOffsetCoords.code)

set_option linter.unusedSectionVars false

@[expose] public section

/-- Where the round of the coordinate `c` ends: at the loop's end, at its head, or at a stop. -/
def NextP [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (hb r0 : List Blk)
    (k base : Nat) (xs : List Coord) (c : Coord) (ys : List Coord) (st1 : MachineState) : Prop :=
  ((ys = [] ∧ ∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c79 (fun _ ↦ hb) (EndP base hb (xs ++ [c])) g' st1) ∨
    ∃ c' ys', ys = c' :: ys' ∧ ∃ h1' h2' g', AtO (pm rt S σ m hb r0) k 5 [1] c38 (fun _ ↦ hb)
      (HeadP base hb (xs ++ [c]) c' ys' h1' h2') g' st1) ∨ Stp st1

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k n base : Nat} {σ : RtState} {m : MachineData}
  {hb r0 h1 hc h2 : List Blk} {xs ys : List Coord} {c : Coord} {g : Nat → BitVec 64} {st : MachineState}

theorem addB_nat {env : Env} {j : Nat} (hb : (env.vars 4).toNat = base) (h : base + (env.vars j).toNat < 2 ^ 64) :
    ((addB j).eval env).toNat = base + (env.vars j).toNat := by
  show (BinOp.apply .add .W64 (env.vars 4) (env.vars j)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hb]
  exact Nat.mod_eq_of_lt h

/-- **One coordinate**, from the loop's head: to the loop's end or to its head. -/
theorem elem_step (hp : Placed LayoutOffsetCoords.code k) (C : (pm rt S σ m hb r0).Ok) (hS : Sc + 176 ≤ S)
    (hrec : ∀ cs, c = .sum cs → ∃ hh, OffTo Stp rt Sc hh ∧ coordsHeight cs ≤ hh) (hok : OffOk base c)
    (hbase : (reg m .rsi).toNat = base)
    (hI : ImageRead layoutImage σ S ((reg m .rdi, 24) :: (reg m .rdx, 24) :: hb) m)
    (hA : AtO (pm rt S σ m hb r0) k 5 [1] c38 (fun _ ↦ hb) (HeadP base hb xs c ys h1 h2) g st) :
    Eventually (step1 Host.exe) (NextP Stp rt S σ m hb r0 k base xs c ys) st := by
  obtain ⟨hc, h2', w1, w2, w3, u1, u2, u3, w0, u0, hG⟩ := open_step C hA
  have hbase5 : (g38.envAt k g st.data).base 5 = g 40 := Env.base_eq (env := g38.envAt k g st.data) (n := 32) rfl
  have hJ := ckJ
  simp only [Bool.and_eq_true] at hJ
  obtain ⟨⟨⟨⟨⟨⟨j0, j1⟩, j2⟩, j3⟩, j4⟩, j5⟩, j6⟩ := hJ
  have hN := ckN
  simp only [Bool.and_eq_true] at hN
  obtain ⟨⟨⟨⟨n29, n52⟩, n57⟩, n60⟩, n71⟩ := hN
  -- the element's tag
  have hT : ∀ t : Nat, w0.toNat = t → AtO (pm rt S σ m hb r0) k 5 [1] (h38 t) (fun _ ↦ hb)
      (fun g d ↦ OpenP base hb xs ys h1 hc h2' g d ∧ WOk c w0 w1 w2 w3 hc d) g st := fun t ht ↦
    hG.learn [⟨5, 0, 8, .lit t⟩] fun w hw ↦ by
      rw [List.mem_singleton] at hw
      subst hw
      refine ⟨rfl, ?_⟩
      show UsizeAt st.data.dmem (off ((g38.envAt k g st.data).base 5) 0) (BitVec.ofNat 64 t).toNat
      rw [hbase5, show off (g 40) 0 = g 40 from BitVec.add_zero _, ← ht, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact u0
  have hbl : ∀ t, blks 5 (h38 t) g = [(g 40, 32)] := fun _ ↦ rfl
  obtain ⟨-, σ1, H1⟩ := hG.p
  have hfile : FileAt layoutImage st.data.dmem := H1.file hI (fun a ha ↦ by
    obtain ⟨b, hb', h⟩ := ha
    rw [List.mem_singleton.mp hb'] at h
    exact ⟨_, List.mem_cons_self, h⟩) fun a ha ↦ by
    obtain ⟨b, hb', h⟩ := ha
    exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'), h⟩
  have hb3 : ∀ t, ((h38 t).envAt k g st.data).base 3 = addrOf ".LJTI469_0" := fun t ↦
    (hG.m.labels ".LJTI469_0" 3 rfl)
  have hr4 : ∀ {A : Cut2} {bl P} {g' : Nat → BitVec 64} {st' : MachineState},
      AtO (pm rt S σ m hb r0) k 5 [1] A bl P g' st' → (g' 4).toNat = base := fun {_ _ _ g' _} h ↦ by
    rw [show g' 4 = reg m .rsi from h.fixed.regs .rsi]
    exact hbase
  have fin : ∀ {st1 : MachineState}, ((ys = [] ∧ ∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c79 (fun _ ↦ hb)
        (EndP base hb (xs ++ [c])) g' st1) ∨
      ∃ c' ys', ys = c' :: ys' ∧ ∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c38 (fun _ ↦ hb)
        (HeadP base hb (xs ++ [c]) c' ys' (h1 ++ hc) h2') g' st1) → NextP Stp rt S σ m hb r0 k base xs c ys st1 :=
            fun h ↦
    .inl (h.imp_right fun ⟨c', ys', e, g', h⟩ ↦ ⟨c', ys', e, _, _, g', h⟩)
  -- the arms that keep the words
  have h60 : (offsetCoord base c = c) → ∀ st1, (∃ g', AtO (pm rt S σ m hb r0) k 5 [1] (arm 60 []) (fun _ ↦ hb)
      (ArmP base hb xs c ys h1 hc h2') g' st1) →
      Eventually (step1 Host.exe) (NextP Stp rt S σ m hb r0 k base xs c ys) st1 := fun hid _ ⟨g', hB⟩ ↦
    (next_step (c := c) hp C n60 w60 hB rfl fun d ⟨e1, e2, e3⟩ ↦ ⟨e1, e2, hid.symm ▸ e3⟩).mono fun _ h ↦ fin h
  obtain ⟨⟨-, -⟩, hW⟩ := (⟨⟨trivial, trivial⟩, H1.box st.data.dmem fun _ _ _ ↦ rfl⟩ :
    (True ∧ True) ∧ OpenP base hb xs ys h1 hc h2' g st.data.dmem ∧ WOk c w0 w1 w2 w3 hc st.data.dmem)
  replace hW := hW.2
  cases c with
  | const v =>
    have ht := hW.1
    refine At2.walk hp (hT 0 ht) (cuts := [60]) (jt := J) Off.h0 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact h60 (by simp only [offsetCoord]) _ (to_arm C j0 (hT 0 ht) (hbl 0) (fun _ ↦ rfl) ht u1 u2 u3 hm hpc)
  | col i =>
    have ht := hW.1
    refine At2.walk hp (hT 1 ht) (cuts := [60]) (jt := J) Off.h1 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨g', hB⟩ := to_arm C j1 (hT 1 ht) (hbl 1) (fun _ ↦ rfl) ht u1 u2 u3 hm
      (jump_to (j := 0) (i := 29) hp hfile rfl (hb3 1) (by decide) rfl rfl hpc)
    refine (next_step (c := .col i) hp C n29 w29 hB rfl fun d ⟨e1, e2, e3⟩ ↦ ⟨e1, e2, ?_⟩).mono fun _ h ↦ fin h
    simp only [offsetCoord, OffOk] at hok ⊢
    obtain ⟨x0, x1, x2⟩ := e3
    refine ⟨x0, (addB_nat (hr4 hB) ?_).trans ?_, x2⟩
    · show base + (g' 42).toNat < _
      rwa [x1]
    · show base + (g' 42).toNat = _
      rw [x1]
  | scaled i v =>
    have ht := hW.1
    refine At2.walk hp (hT 2 ht) (cuts := [60]) (jt := J) Off.h2 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨g', hB⟩ := to_arm C j2 (hT 2 ht) (hbl 2) (fun _ ↦ rfl) ht u1 u2 u3 hm
      (jump_to (j := 1) (i := 52) hp hfile rfl (hb3 2) (by decide) rfl rfl hpc)
    refine (next_step (c := .scaled i v) hp C n52 w52 hB rfl fun d ⟨e1, e2, e3⟩ ↦ ⟨e1, e2, ?_⟩).mono fun _ h ↦ fin h
    simp only [offsetCoord, OffOk] at hok ⊢
    obtain ⟨x0, x1, x2⟩ := e3
    refine ⟨x0, (addB_nat (hr4 hB) ?_).trans ?_, x2⟩
    · show base + (g' 42).toNat < _
      rwa [x1]
    · show base + (g' 42).toNat = _
      rw [x1]
  | prod i j v =>
    have ht := hW.1
    refine At2.walk hp (hT 3 ht) (cuts := [60]) (jt := J) Off.h3 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨g', hB⟩ := to_arm C j3 (hT 3 ht) (hbl 3) (fun _ ↦ rfl) ht u1 u2 u3 hm
      (jump_to (j := 2) (i := 57) hp hfile rfl (hb3 3) (by decide) rfl rfl hpc)
    refine (next_step (c := .prod i j v) hp C n57 w57 hB rfl fun d ⟨e1, e2, e3⟩ ↦ ⟨e1, e2, ?_⟩).mono fun _ h ↦ fin h
    simp only [offsetCoord, OffOk] at hok ⊢
    obtain ⟨x0, x1, x2, x3⟩ := e3
    refine ⟨x0, (addB_nat (hr4 hB) ?_).trans ?_, (addB_nat (hr4 hB) ?_).trans ?_, x3⟩
    · show base + (g' 42).toNat < _
      rw [x1]
      exact hok.1
    · show base + (g' 42).toNat = _
      rw [x1]
    · show base + (g' 43).toNat < _
      rw [x2]
      exact hok.2
    · show base + (g' 43).toNat = _
      rw [x2]
  | index =>
    have ht := hW.1
    refine At2.walk hp (hT 4 ht) (cuts := [60]) (jt := J) Off.h4 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact h60 (by simp only [offsetCoord]) _ (to_arm C j4 (hT 4 ht) (hbl 4) (fun _ ↦ rfl) ht u1 u2 u3 hm
      (jump_to (j := 3) (i := 60) hp hfile rfl (hb3 4) (by decide) rfl rfl hpc))
  | pub s =>
    have ht := hW.1
    refine At2.walk hp (hT 5 ht) (cuts := [60]) (jt := J) Off.h5 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact h60 (by simp only [offsetCoord]) _ (to_arm C j5 (hT 5 ht) (hbl 5) (fun _ ↦ rfl) ht u1 u2 u3 hm
      (jump_to (j := 4) (i := 60) hp hfile rfl (hb3 5) (by decide) rfl rfl hpc))
  | sum cs' =>
    have ht := hW.1
    obtain ⟨hh, hto, hht⟩ := hrec cs' rfl
    refine At2.walk hp (hT 6 ht) (cuts := [60]) (jt := J) Off.h6 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨g', hB⟩ := to_arm C j6 (hT 6 ht) (hbl 6) (fun _ ↦ rfl) ht u1 u2 u3 hm
      (jump_to (j := 5) (i := 64) hp hfile rfl (hb3 6) (by decide) rfl rfl hpc)
    refine Eventually.bind (call_step hp C hS hto hht (by simpa only [OffOk] using hok) hbase hI hB) fun st2 h ↦
      h.elim (fun ⟨g2, hD⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
    exact (next_step (c := .sum cs') hp C n71 w71 hD rfl fun d h ↦ h).mono fun _ h ↦ fin h

/-- **The loop.** -/
theorem loop (hp : Placed LayoutOffsetCoords.code k) (C : (pm rt S σ m hb r0).Ok) (hS : Sc + 176 ≤ S)
    (hbase : (reg m .rsi).toNat = base)
    (hI : ImageRead layoutImage σ S ((reg m .rdi, 24) :: (reg m .rdx, 24) :: hb) m) :
    ∀ (ys xs : List Coord) (c : Coord) (h1 h2 : List Blk) (g : Nat → BitVec 64) (st : MachineState),
      (∀ c' ∈ c :: ys, OffOk base c' ∧ ∀ cs, c' = .sum cs → ∃ hh, OffTo Stp rt Sc hh ∧ coordsHeight cs ≤ hh) →
      AtO (pm rt S σ m hb r0) k 5 [1] c38 (fun _ ↦ hb) (HeadP base hb xs c ys h1 h2) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c79 (fun _ ↦ hb)
        (EndP base hb (xs ++ c :: ys)) g' st1) ∨ Stp st1) st
  | ys, xs, c, h1, h2, g, st, hall, hA => by
    obtain ⟨hok, hrec⟩ := hall c List.mem_cons_self
    refine Eventually.bind (elem_step hp C hS hrec hok hbase hI hA) fun st1 h ↦ ?_
    rcases h with (⟨rfl, h⟩ | ⟨c', ys', rfl, h1', h2', g', hB⟩) | h
    · exact .done _ (.inl h)
    · have := loop hp C hS hbase hI ys' (xs ++ [c]) c' h1' h2' g' st1 (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)) hB
      rwa [List.append_assoc] at this
    · exact .done _ (.inr h)

theorem offsOk_mem : ∀ {cs : List Coord}, OffsOk base cs → ∀ c ∈ cs, OffOk base c
  | c :: cs, h, x, hx => by
    simp only [OffsOk] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact offsOk_mem h.2 x hx

theorem height_mem : ∀ {cs cs' : List Coord}, Coord.sum cs' ∈ cs → coordsHeight cs' + 1 ≤ coordsHeight cs
  | c :: cs, cs', hx => by
    simp only [coordsHeight]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [coordHeight]
      omega
    · have := height_mem hx
      omega

/-- **The loop's end to the return.** -/
theorem end_step (hp : Placed LayoutOffsetCoords.code k) (C : (pm rt S σ m hb r0).Ok) (hS : Sc + 176 ≤ S)
    (hd : OffDrop.DropTo Stp rt Sc) {cs : List Coord}
    (hA : AtO (pm rt S σ m hb r0) k 5 [1] c79 (fun _ ↦ hb) (EndP base hb cs) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (st1.pc = retOf m ∧ rspOf st1.data = rspOf m + 8#64 ∧ ∃ σ2,
      Eff rt S σ σ2 (InRegions [(reg m .rdi, 24)]) hb hb m st1.data ∧
        VecE CoordE 32 st1.data.dmem (reg m .rdi) (cs.map (offsetCoord base)) hb) ∨ Stp st1) st := by
  have hr : rsOk 176 5 c79 = true := by decide +kernel
  have hb0 : (c79.regions g)[0]? = some ((pm rt S σ m hb r0).base, 184) := hA.reg0 hr
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have s4' : (pm rt S σ m hb r0).base.toNat = (rspOf m).toNat - 176 := s4
  have s1' : S ≤ (rspOf m).toNat := s1
  refine Eventually.bind (p := fun st1 ↦ (∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c90 (fun _ ↦ hb)
    (fun g d ↦ BufAt CoordE 32 d (g 30).toNat (g 31) (cs.map (offsetCoord base)) hb ∧
        (g 53).toNat = cs.length) g' st1) ∨
      Stp st1) ?_ fun st1 h ↦ h.elim (fun ⟨g', hB⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  · refine At2.walk hp hA (cuts := []) (jt := J) w79 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have ebase : (c79.envAt k g st.data).base 0 = (pm rt S σ m hb r0).base :=
      Env.base_eq (env := c79.envAt k g st.data) hb0
    have rdi : reg st1.data .rdi = off (pm rt S σ m hb r0).base 40 := reg_ptr hm 40 rg79 ebase
    refine (AtO.callC (B := c90) (Stp := Stp) (Sc := Sc) (gv := []) (rest := hb) (bl' := fun _ _ ↦ hb)
      (P' := fun _ g d ↦ BufAt CoordE 32 d (g 30).toNat (g 31) (cs.map (offsetCoord base)) hb ∧
        (g 53).toNat = cs.length) C hA hm hpc hd ok79 ck79 hS .rfl (fun a ha ↦ (inRegions_nil ha).elim)
      (fun hsp b hb' ↦ ?_) (List.pairwise_singleton _ _) (fun a ha ↦ (inRegions_nil ha).elim)
      (fun σ' H hsp ↦ ?_) fun σ' came d2 H hpost ↦ ?_).mono fun _ h ↦ h.imp_left fun ⟨_, g', h⟩ ↦ ⟨g', h⟩
    · simp only [objAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb'
      subst hb'
      rw [rdi]
      obtain ⟨n1, n2⟩ := C.slot_off (o := 40) (n := 32) hsp hS (by decide) (by show 40 + 32 ≤ 176; decide) (by decide)
      exact ⟨Nat.succ_pos 31, n1, fun a ha ↦ ⟨.inl (n2 a ha).1, (n2 a ha).2⟩⟩
    · unfold OffDrop.Spent
      rw [rdi]
      refine ⟨leafWord (st := st) (v := .lit 8) hm (List.all_eq_true.mp wd79 _ (by decide)) hb0, ?_, ?_, ?_⟩
      · rw [off_off]
        exact leafWord (st := st) (v := .lit 8) hm (List.all_eq_true.mp wd79 _ (by decide)) hb0
      · rw [off_off]
        exact leafWord (st := st) (v := .lit 0) hm (List.all_eq_true.mp wd79 _ (by decide)) hb0
      · rw [off_off]
        exact leafWord (st := st) (v := .lit 8) hm (List.all_eq_true.mp wd79 _ (by decide)) hb0
    · have hpost : came = [] := hpost
      subst hpost
      refine ⟨.rfl, fun hs d hd' ↦ ?_⟩
      obtain ⟨q1, q2, q3⟩ := H.box _ fun _ _ _ ↦ rfl
      refine ⟨q1.move coordE_movable fun y hy ↦ (hd' y hy inRegions_nil).trans (hs y hy fun h ↦ ?_), ?_⟩
      · obtain ⟨_, h, _⟩ := h
        exact nomatch h
      · have hx := q1.1.1
        rw [List.length_map] at hx
        show (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (g 34) (g 31)) (BitVec.ofNat 64 5)).toNat = _
        have e : g 34 - g 31 = BitVec.ofNat 64 (32 * cs.length) := by
          rw [q2, off, BitVec.add_comm, BitVec.add_sub_cancel]
        simp only [BinOp.apply, low_W64, ext_W64, e]
        show ((BitVec.ofNat 64 (32 * cs.length)) >>> 5).toNat = _
        · rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
          omega
  refine At2.walk hp hB (cuts := []) (jt := J) w90 ⟨trivial, trivial⟩
      ⟨fun st2 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ?_), trivial⟩
  obtain ⟨a1, a2, σ2, E, H⟩ := AtO.ret C hB hm hpc ckR
  obtain ⟨q1, q2⟩ := H.box _ fun _ _ _ ↦ rfl
  have hb1 : (c90.regions g')[1]? = some (reg m .rdi, 24) := by
    show some (g' 5, 24) = _
    rw [show g' 5 = reg m .rdi from hB.fixed.regs .rdi]
  refine ⟨a1, a2, σ2, E, _, _, ⟨?_, ?_, ?_⟩, q1⟩
  · have := leafWord (st := st1) (r := 1) (o := 0) (v := .var 30) hm (List.all_eq_true.mp wd90 _ (by decide)) hb1
    rwa [show off (reg m .rdi) 0 = reg m .rdi from BitVec.add_zero _] at this
  · exact leafWord (st := st1) (v := .var 31) hm (List.all_eq_true.mp wd90 _ (by decide)) hb1
  · rw [List.length_map, ← q2]
    exact leafWord (st := st1) (v := .var 53) hm (List.all_eq_true.mp wd90 _ (by decide)) hb1

/-- **The entry**, to the loop's head or, for no coordinate, to its end. -/
theorem entry_step (hp : Placed LayoutOffsetCoords.code k) (C : (pm rt S σ m hb r0).Ok)
    (hcall : CallOk rt S σ (objAt m [(.rdi, 24), (.rdx, 24)]) hb m) {hh : Nat} {cs : List Coord}
    (hpre : OffPre S hh base cs hb σ m) :
    Eventually (step1 Host.exe) (fun st1 ↦ (cs = [] ∧ ∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c79 (fun _ ↦ hb)
        (EndP base hb cs) g' st1) ∨
      ∃ c ys, cs = c :: ys ∧ ∃ h1 h2 g', AtO (pm rt S σ m hb r0) k 5 [1] c38 (fun _ ↦ hb)
        (HeadP base hb [] c ys h1 h2) g' st1) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨⟨cap, p, ⟨u0, u1, u2⟩, hbuf⟩, hbase, hoks, hht, hI⟩ := hpre
  have hob : ObjOk (pm rt S σ m hb r0) [(.rdi, 24), (.rdx, 24)] [1] := hcall.obj fun r hr ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨0, _, rfl, rfl, List.mem_singleton_self _⟩
  have hK : (".LCPI469_0", usizes [8, 8, 0, 8]) ∈ layoutImage.tables := by
    unfold layoutImage layoutOwn
    simp only [List.mem_append]
    exact .inr (.inl (.inr (List.mem_singleton_self _)))
  have hcst : CstOk (pm rt S σ m hb r0) [(.rdi, 24), (.rdx, 24)] Off.cs := by
    refine cstOk_image (I := layoutImage) (areas := (reg m .rdi, 24) :: (reg m .rdx, 24) :: hb) hI (fun q hq ↦ ?_)
      (fun a ⟨b, hb', h⟩ ↦ ⟨b, ?_, h⟩) fun a ⟨b, hb', h⟩ ↦ ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'), h⟩
    · simp only [Off.cs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide, mem_fixed_jump (I := layoutImage) (j := layoutJumps.head (by decide)) List.mem_cons_self⟩
      · exact ⟨by decide, mem_fixed_table hK⟩
    · simp only [objAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hreg4 : ((e0.envAt k (startG (pm rt S σ m hb r0) [] Off.cs) m)).base 4 = addrOf ".LCPI469_0" :=
    Env.base_eq (n := 32) rfl
  have hA := AtO.start (k := k) (syms := []) (ret := 0) (ro := [2]) (cs := Off.cs) (bd := bd)
    (P := fun _ d ↦ BufAt CoordE 32 d cap p cs hb) C hob (fun _ h ↦ nomatch h) hcst (fun q hq ↦ by
      rw [bd, List.mem_singleton] at hq
      subst hq
      refine align_ok (e := 5) (o := 0) hreg4 (by decide) ?_
      rw [show off (addrOf ".LCPI469_0") 0 = addrOf ".LCPI469_0" from BitVec.add_zero _]
      exact hI.link.align (".LCPI469_0", 32) (by
        unfold layoutImage
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))
    (by show 8 ≤ 176; decide) fun d hd ↦ hbuf.move coordE_movable hd
  have hwd := fun i (hi : i < [8, 8, 0, 8].length) ↦ usizes_word (hI.file.table _ hK).1 (by decide) i hi
  have hA : AtO (pm rt S σ m hb r0) k 5 [1] e1 (fun _ ↦ hb) (fun _ d ↦ BufAt CoordE 32 d cap p cs hb)
      (startG (pm rt S σ m hb r0) [] Off.cs) ⟨m, Host.addrOf k⟩ := hA.learn ws4 fun w hw ↦ by
    simp only [ws4, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    all_goals refine ⟨rfl, ?_⟩
    · exact (congrArg (fun a ↦ UsizeAt m.dmem (off a 0) 8) hreg4).mpr (hwd 0 (by decide))
    · exact (congrArg (fun a ↦ UsizeAt m.dmem (off a 8) 8) hreg4).mpr (hwd 1 (by decide))
    · exact (congrArg (fun a ↦ UsizeAt m.dmem (off a 16) 0) hreg4).mpr (hwd 2 (by decide))
    · exact (congrArg (fun a ↦ UsizeAt m.dmem (off a 24) 8) hreg4).mpr (hwd 3 (by decide))
  generalize hG : startG (pm rt S σ m hb r0) [] Off.cs = g at hA
  have hb2 : (e1.envAt k g m).base 2 = reg m .rdx := by
    refine (Env.base_eq (env := e1.envAt k g m) (n := 24) rfl).trans ?_
    exact hA.fixed.regs .rdx
  have l0 : ((Sym.load 2 0 8).eval (e1.envAt k g m)).toNat = cap := load_of hb2 (by
    rw [show off (reg m .rdx) 0 = reg m .rdx from BitVec.add_zero _]
    exact u0)
  have l1 : (Sym.load 2 8 8).eval (e1.envAt k g m) = p := BitVec.eq_of_toNat_eq (load_of hb2 u1)
  have l2 : ((Sym.load 2 16 8).eval (e1.envAt k g m)).toNat = cs.length := load_of hb2 u2
  have hk := ckE
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  refine At2.walk hp hA (cuts := [38, 79]) (jt := J) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ (.inl ?_), fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  · have hz : (Sym.load 2 16 8).eval (e1.envAt k g m) = 0 := (null_test _ hc0.1).mpr rfl
    have hnil : cs = [] := by
      rw [← List.length_eq_zero_iff, ← l2, hz]
      rfl
    subst hnil
    refine ⟨rfl, _, AtO.edge (B := c79) (σs := σE79) C hA hm hpc k1 k2 fun σ' H ↦ H.move .rfl opIn_nil fun d hd ↦ ?_⟩
    have hB := H.box d fun a ha _ ↦ hd a ha inRegions_nil
    show BufAt CoordE 32 d ((Sym.load 2 0 8).eval (e1.envAt k g m)).toNat ((Sym.load 2 8 8).eval (e1.envAt k g m))
        [] hb ∧
      (Sym.load 2 8 8).eval (e1.envAt k g m) = off ((Sym.load 2 8 8).eval (e1.envAt k g m)) 0 ∧
        ((Sym.load 2 8 8).eval (e1.envAt k g m)).toNat + 0 < 2 ^ 64
    rw [l0, l1]
    exact ⟨hB, (BitVec.add_zero _).symm, p.isLt⟩
  · have hz : (Sym.load 2 16 8).eval (e1.envAt k g m) ≠ 0 := fun h ↦ Bool.noConfusion ((null_test _ hc0.1).mp h)
    have hne : cs ≠ [] := by
      rintro rfl
      exact hz (BitVec.eq_of_toNat_eq l2)
    obtain ⟨c, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨o0, hx, e, harr⟩ := hbuf
    have hcap : 0 < cap := Nat.lt_of_lt_of_le (Nat.succ_pos _) o0.1
    refine ⟨c, ys, rfl, [], hx, _, AtO.edge (B := c38) (σs := σE38) C hA hm hpc k3 k4 fun σ' H ↦
      H.move .rfl opIn_nil fun d hd ↦ ?_⟩
    have hB := H.box d fun a ha _ ↦ hd a ha inRegions_nil
    have hl := H.block (b := (p, 32 * cap)) (e ▸ List.mem_append_right _ (mem_bufB hcap))
    have hlt : p.toNat + 32 * cap < 2 ^ 64 := (H.apart.2.2 _ hl).2.2.2.2.2
    have hsh : (Sym.bin .shl .W64 (.load 2 16 8) (.lit 5)).eval (e1.envAt k g m) = BitVec.ofNat 64
        (32 * (ys.length + 1)) := by
      have hn : (Sym.load 2 16 8).eval (e1.envAt k g m) = BitVec.ofNat 64 (ys.length + 1) := by
        have hlt := ((Sym.load 2 16 8).eval (e1.envAt k g m)).isLt
        rw [l2] at hlt
        apply BitVec.eq_of_toNat_eq
        rw [l2, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt hlt).symm
      show BinOp.apply .shl .W64 ((Sym.load 2 16 8).eval (e1.envAt k g m)) (BitVec.ofNat 64 5) = _
      rw [hn]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount Width.W64 5#64 = 5 from rfl]
      · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
    obtain ⟨-, h', e', harr'⟩ := hB
    obtain rfl : h' = hx := List.append_cancel_right (e'.symm.trans e)
    have e30 : (gOf σE38 (e1.envAt k g m) 30).toNat = cap := l0
    have e31 : gOf σE38 (e1.envAt k g m) 31 = p := l1
    have e40 : gOf σE38 (e1.envAt k g m) 40 = p := l1
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, Nat.succ_pos _⟩, ?_, rfl, ?_⟩
    · rw [e30, e31]
      show HdrOk cap p (0 + ys.length + 1)
      rw [Nat.zero_add]
      exact o0
    · rw [e30, e31]
      exact hlt
    · rw [e31]
      show BinOp.apply .add .W64 ((Sym.bin .shl .W64 (.load 2 16 8) (.lit 5)).eval (e1.envAt k g m))
        ((Sym.load 2 8 8).eval (e1.envAt k g m)) = off p (32 * (0 + ys.length + 1))
      rw [hsh, l1, Nat.zero_add]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · rw [e40, e31]
      exact (BitVec.add_zero _).symm
    · show ((Sym.bin .shl .W64 (.load 2 16 8) (.lit 5)).eval (e1.envAt k g m)).toNat = 32 * (0 + ys.length + 1 - 0)
      rw [hsh, BitVec.toNat_ofNat, Nat.zero_add, Nat.sub_zero]
      have := o0.1
      rw [List.length_cons] at this
      exact Nat.mod_eq_of_lt (by omega)
    · show hb = [] ++ h' ++ bufB (gOf σE38 (e1.envAt k g m) 31) 32 (gOf σE38 (e1.envAt k g m) 30).toNat
      rw [e30, e31, List.nil_append]
      exact e
    · rw [e40]
      exact harr'

/-- **`offset_coords` meets its contract** for coordinates of height at most `h`. -/
theorem offTo {kd : Nat} (hp : Placed LayoutOffsetCoords.code k)
    (hpd : Placed ProverX64V3Clmul.Bus.LeafCoordMap.code kd) :
        ∀ {h S : Nat}, 176 * (h + 1) + 64 ≤ S → OffTo Stp rt S h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro S hS base cs hb σ m ⟨hcall, hpre⟩
    rw [show Kraken.label! offLabel = Host.addrOf k from hp.label (j := 0) rfl]
    obtain ⟨r0, C⟩ := hcall.pm (F := 176) (wl := [(reg m .rdi, 24)]) (by omega) fun b hb' ↦ by
      rw [List.mem_singleton] at hb'
      subst hb'
      exact List.mem_cons_self
    replace C : (pm rt S σ m hb r0).Ok := C
    have hI := hpre.2.2.2.2
    have hSc : (S - 176) + 176 ≤ S := by omega
    have hd : OffDrop.DropTo Stp rt (S - 176) := OffDrop.dropTo hpd (by omega)
    have hfin : ∀ {st1}, (∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c79 (fun _ ↦ hb) (EndP base hb cs) g' st1) →
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ2 came,
          Eff rt S σ σ2 (InRegions [(reg m .rdi, 24)]) hb came m st.data ∧ came = hb ∧
            VecE CoordE 32 st.data.dmem (reg m .rdi) (cs.map (offsetCoord base)) hb) ∨ Stp st) st1 := fun ⟨g', hA⟩ ↦
      (end_step hp C hSc hd hA).mono fun _ h ↦ h.imp_left fun ⟨a1, a2, σ2, E, hv⟩ ↦ ⟨a1, a2, σ2, hb, E, rfl, hv⟩
    refine Eventually.bind (entry_step hp C hcall hpre) fun st1 h1 ↦ ?_
    rcases h1 with ⟨-, h1⟩ | ⟨c, ys, rfl, h1, h2, g', hA⟩
    · exact hfin h1
    · refine Eventually.bind (loop hp C hSc hpre.2.1 hI ys [] c h1 h2 g' st1 (fun c' hc' ↦
        ⟨offsOk_mem hpre.2.2.1 c' hc', fun cs' e ↦ ?_⟩) hA) fun st2 h ↦ h.elim hfin fun h ↦ .done _ (.inr h)
      have hh := height_mem (e ▸ hc')
      have hle := hpre.2.2.2.1
      exact ⟨h - 1, ih (h - 1) (by omega) (by omega), by omega⟩

end

#guard_axioms offTo

end ProverAsm.Bus.X64.LayoutOf.Fn.Off
