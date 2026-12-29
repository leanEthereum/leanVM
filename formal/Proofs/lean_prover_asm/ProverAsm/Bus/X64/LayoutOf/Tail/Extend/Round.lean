module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Extend.Cuts
public import ProverAsm.Bus.X64.LayoutOf.Tail.Extend.Inv
public import ProverAsm.Bus.X64.LayoutOf.Fn.OffCoords
import ProverAsm.Heavy

/-!
# `extend_trusted`: one tuple

`round`: from the loop's head with the tuples `cs :: css`, `offset_coords` makes the coordinates of `cs`, and the new
`Block` is in its place; the loop goes on, or ends.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Fn.Off (OffTo OffPre offLabel word_res)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk BlkAt blks inRegions_append inRegions_perm inRegions_one inRegions_nil Same
  leafWord off_off scratchRet_of_scratch)
open ProverX64V3Clmul.Bus.LeafBlockMap
open LeanVM.Protocol.Verifier (globalColumnBases)

@[expose] public section

/-- The call. -/
def pm (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (gv r0 : List Blk) : Pm :=
  ⟨rt, S, 208, σ, m, [(reg m .rdi, 24), (reg m .rsi, 64)], gv, r0⟩

/-- The caller's ranges and blocks. -/
def areas (m : MachineData) (gv : List Blk) : List Blk := (reg m .rdi, 24) :: (reg m .rsi, 64) :: gv

/-- What the closure's places hold. -/
def Refs (t ka ro : Nat) (y : ExtRefs) (d : DataMem) : Prop :=
  UsizeAt d (off y.taus (8 * t)) ka ∧ UsizeAt d y.t t ∧ UsizeAt d (off y.rows (8 * t)) ro ∧
    UsizeAt d y.base (globalColumnBases.getD t 0)

/-- **What stays the same in the call**: the closure's places, only read, and the loaded image. -/
structure Ctx [Host] (S : Nat) (σ : RtState) (m : MachineData) (gv : List Blk) (t ka ro : Nat) (y : ExtRefs) :
    Prop where
  ht : t < 6
  rdo : ∀ r ∈ [(y.taus, 48), (y.t, 8), (y.rows, 48), (y.base, 8)], RoAt σ S (areas m gv) m r.1 r.2
  refs : Refs t ka ro y m.dmem
  image : ImageRead layoutImage σ S (areas m gv) m

/-- The ghosts of the closure's places. -/
def Pl (y : ExtRefs) (g : Nat → BitVec 64) : Prop := g 20 = y.taus ∧ g 21 = y.t ∧ g 22 = y.rows ∧ g 23 = y.base

/-- At the loop's head, or at its end. -/
def LoopP (y : ExtRefs) (x : Bufs) (L : List Blk) (bs : List Block) (css : List (List Coord)) (hV hT : List Blk)
    (g : Nat → BitVec 64) (d : DataMem) : Prop := Pl y g ∧ Inv x L bs css hV hT g d

/-- In a round, before the call. -/
def OpenP (y : ExtRefs) (x : Bufs) (L : List Blk) (bs : List Block) (cs : List Coord) (css : List (List Coord))
    (cap : Nat) (p : BitVec 64) (hV hc hT : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Pl y g ∧ Gh x bs.length (css.length + 1) g ∧ Opn x L bs css hV hc hT d ∧ BufAt CoordE 32 d cap p cs hc

/-- After it: the new block's five words are ghosts. -/
def MadeP (y : ExtRefs) (x : Bufs) (L : List Blk) (bs : List Block) (b : Block) (css : List (List Coord))
    (hV hc hT : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Pl y g ∧ Gh x bs.length (css.length + 1) g ∧ Opn x L bs css hV hc hT d ∧
    BufAt CoordE 32 d (g 50).toNat (g 51) b.coords hc ∧ (g 52).toNat = b.coords.length ∧ (g 45).toNat = b.kappa ∧
      (g 46).toNat = b.rows

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sh k t ka ro cap : Nat} {σ σ' : RtState}
  {m : MachineData} {gv r0 L hV hc hT op : List Blk} {y : ExtRefs} {x : Bufs} {bs : List Block} {b : Block}
  {cs : List Coord} {css : List (List Coord)} {p : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}
  {d d' : DataMem} {P : DataMem → Prop}

/-- The closure's places keep their words. -/
theorem Ctx.kept (X : Ctx S σ m gv t ka ro y) {dd : MachineData} (H : HeldO (pm rt S σ m gv r0) L op P σ' dd) :
    Refs t ka ro y dd.dmem := by
  have ht := X.ht
  have key : ∀ (a : BitVec 64) (n o v : Nat), (a, n) ∈ [(y.taus, 48), (y.t, 8), (y.rows, 48), (y.base, 8)] →
      o + 8 ≤ n → UsizeAt m.dmem (off a o) v → UsizeAt dd.dmem (off a o) v := fun a n o v hr ho h ↦ by
    refine ProverAsm.Bus.X64.LayoutTables.UsizeAt.move h fun i hi ↦ ?_
    obtain ⟨-, -, hb⟩ := X.rdo _ hr
    obtain ⟨h1, h2, h3, h4⟩ := hb (off a o + BitVec.ofNat 64 i) (by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_base (by show o + i < n; omega))
    refine H.same ?_ ?_
    · rintro (h | h | ⟨b, hb, h⟩)
      · exact h2 h
      · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome h1 h
      · exact h4 ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), h⟩
    · rintro (h | ⟨b, hb, h⟩)
      · exact h3 (scratchRet_of_scratch h)
      · exact h4 ⟨b, List.mem_append_left gv hb, h⟩
  obtain ⟨u1, u2, u3, u4⟩ := X.refs
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  refine ⟨key _ 48 _ _ (by simp) (by omega) u1, ?_, key _ 48 _ _ (by simp) (by omega) u3, ?_⟩
  · have := key y.t 8 0 t (by simp) (by omega) (by rw [hz]; exact u2)
    rwa [hz] at this
  · have := key y.base 8 0 _ (by simp) (by omega) (by rw [hz]; exact u4)
    rwa [hz] at this

/-- A word that a leaf wrote in the frame. -/
theorem wrote_word {env : Env} {Sy : SState} {dd : MachineData} {bb : BitVec 64} {o : Nat} {v : Sym}
    (hm : Match env Sy dd) (hb : env.regions[0]? = some (bb, 216)) (h : wrote Sy o v = true) :
    UsizeAt dd.dmem (off bb o) (v.eval env).toNat := by
  simp only [wrote, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ProverAsm.Bus.X64.usizeAt_of_bytes (ProverAsm.Bus.X64.word_at (env := env) hm hb h.1 fun i hi ↦ ?_)
  have := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  rwa [beq_iff_eq] at this

omit [Host] in
/-- The open round, in another memory. -/
theorem open_move (h : Opn x L bs css hV hc hT d) (hb : BufAt CoordE 32 d cap p cs hc)
    (hs : Sep x bs.length (css.length + 1) (hV ++ (hc ++ hT)))
    (hd : ∀ a, InRegions L a → ¬ InRegions [x.blk bs.length, x.tup (css.length + 1)] a → d'.get? a = d.get? a) :
    Opn x L bs css hV hc hT d' ∧ BufAt CoordE 32 d' cap p cs hc := by
  obtain ⟨G, e, D⟩ := h
  have hd' : ∀ a, InRegions L a → ¬ InRange (x.blk bs.length).1 40 a → ¬ InRange (x.tup (css.length + 1)).1 24 a →
      d'.get? a = d.get? a := fun a ha h1 h2 ↦ hd a ha fun ⟨b, hb, h⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h1 h
    · exact h2 h
  refine ⟨⟨G, e, D.move G ⟨fun a ha ↦ hs.heap a ?_, hs.q, hs.p⟩ fun a ha ↦ hd' a ?_⟩,
    hb.move coordE_movable fun a ha ↦ ?_⟩
  · simp only [inRegions_append] at ha ⊢
    tauto
  · rw [e]
    simp only [inRegions_append] at ha ⊢
    tauto
  · have hh : InRegions (hV ++ (hc ++ hT)) a := by
      simp only [inRegions_append]
      exact .inr (.inl ha)
    exact hd' a (e ▸ inRegions_append.mpr (.inl hh)) (hs.heap a hh).1 (hs.heap a hh).2

omit [Host] in
/-- The open regions are the block's place and the tuple's. -/
theorem blks_open {A : Cut2} (h : A.rs = g39.rs) {r : Nat} (hg : Gh x bs.length r g) :
    blks 8 A g = [x.blk bs.length, x.tup r] := by
  obtain ⟨-, -, -, -, -, h1, h2, -⟩ := hg
  unfold blks Cut.regions
  show List.drop 8 (A.rs.map _) = _
  rw [h]
  show [(g 41, 40), (g 40, 24)] = _
  rw [h1, h2]
  rfl

/-- **The head's tuple opens**, with the place of the new block. -/
theorem open_step (X : Ctx S σ m gv t ka ro y) (C : (pm rt S σ m gv r0).Ok)
    (hA : AtO (pm rt S σ m gv r0) k 8 [1, 2] c39 (fun _ ↦ L) (LoopP y x L bs (cs :: css) hV hT) g st) :
    ∃ cap p hc hT', UsizeAt st.data.dmem (x.tup (css.length + 1)).1 cap ∧
      UsizeAt st.data.dmem (off (x.tup (css.length + 1)).1 8) p.toNat ∧
      UsizeAt st.data.dmem (off (x.tup (css.length + 1)).1 16) cs.length ∧
      AtO (pm rt S σ m gv r0) k 8 [1, 2] (h39 t) (fun _ ↦ L) (OpenP y x L bs cs css cap p hV hc hT') g st := by
  obtain ⟨-, σ1, H⟩ := hA.p
  obtain ⟨pl, G, gh, e, D1, D2⟩ := H.box _ fun _ _ _ ↦ rfl
  obtain ⟨hc, hT', rfl, ⟨cap, p, ⟨w0, w1, w2⟩, hb⟩, D2⟩ := D2
  have hr := G.hr
  have e2 : off (off x.p (24 * (x.n - (cs :: css).length))) 24 = off x.p (24 * (x.n - css.length)) := by
    rw [off_off]
    congr 1
    simp only [List.length_cons] at hr ⊢
    omega
  rw [e2] at D2
  have hO : Opn x L bs css hV hc hT' st.data.dmem := ⟨G, e, D1, D2⟩
  have hs := G.sep (Nat.succ_pos _) H e
  refine ⟨cap, p, hc, hT', w0, w1, w2, ?_⟩
  have hG : AtO (pm rt S σ m gv r0) k 8 [1, 2] g39 (fun _ ↦ L) (OpenP y x L bs cs css cap p hV hc hT') g st := by
    refine AtO.edge (B := g39) (σs := []) C hA hA.m hA.pc okG ckG fun σ' H' ↦ ?_
    have hop : blks 8 g39 (gOf [] (c39.envAt k g st.data)) = [x.blk bs.length, x.tup (css.length + 1)] :=
      blks_open rfl gh
    rw [hop]
    exact H'.move .rfl (G.opIn (Nat.succ_pos _) H' e) fun d hd ↦ ⟨pl, gh, open_move hO hb hs hd⟩
  refine hG.learn [⟨5, 0, 8, .lit t⟩] fun w hw ↦ ?_
  rw [List.mem_singleton] at hw
  subst hw
  refine ⟨rfl, ?_⟩
  have hb5 : (g39.envAt k g st.data).base 5 = y.t := (Env.base_eq (n := 8) rfl).trans pl.2.1
  show UsizeAt st.data.dmem (off ((g39.envAt k g st.data).base 5) 0) (BitVec.ofNat 64 t).toNat
  rw [hb5, show off y.t 0 = y.t from BitVec.add_zero _, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans X.ht (by decide))]
  exact (X.kept H).2.1

/-- **The call of `offset_coords`.** -/
theorem call_step (hp : Placed code k) (X : Ctx S σ m gv t ka ro y) (C : (pm rt S σ m gv r0).Ok) (hS : Sh + 208 ≤ S)
    (hoff : OffTo Stp rt Sh 2)
    (hok : OffsOk (globalColumnBases.getD t 0) cs ∧ coordsHeight cs ≤ 2)
    (w0 : UsizeAt st.data.dmem (x.tup (css.length + 1)).1 cap)
    (w1 : UsizeAt st.data.dmem (off (x.tup (css.length + 1)).1 8) p.toNat)
    (w2 : UsizeAt st.data.dmem (off (x.tup (css.length + 1)).1 16) cs.length)
    (hA : AtO (pm rt S σ m gv r0) k 8 [1, 2] (h39 t) (fun _ ↦ L) (OpenP y x L bs cs css cap p hV hc hT) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (pm rt S σ m gv r0) k 8 [1, 2] c59 (fun _ ↦ L)
      (MadeP y x L bs ⟨ka, ro, cs.map (offsetCoord (globalColumnBases.getD t 0))⟩ css hV hc hT) g' st1) ∨ Stp st1)
      st := by
  have hck := List.all_eq_true.mp ckCall t (List.mem_range.mpr X.ht)
  unfold callG at hck
  split at hck
  swap
  · cases hck
  rename_i conds Sy l i hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, callS] at hck
  obtain ⟨⟨rfl, rfl⟩, ⟨⟨⟨⟨okC, ckC⟩, rg1, rg2, rg3⟩, wd1⟩, wd2⟩, wd3⟩ := hck
  have hr : rsOk 208 8 (h39 t) = true := by
    have := ckC
    simp only [callCk, Bool.and_eq_true] at this
    exact this.1.1.1.1.1.1
  have hb0 : ((h39 t).regions g)[0]? = some ((pm rt S σ m gv r0).base, 216) := hA.reg0 hr
  obtain ⟨-, σ0, H0⟩ := hA.p
  obtain ⟨pl, gh, hO, hbuf⟩ := H0.box _ fun _ _ _ ↦ rfl
  obtain ⟨u1, -, u3, u4⟩ := X.kept H0
  have hb9 : ((h39 t).envAt k g st.data).base 9 = (x.tup (css.length + 1)).1 :=
    (Env.base_eq (n := 24) rfl).trans gh.2.2.2.2.2.1
  have hb4 : ((h39 t).envAt k g st.data).base 4 = y.taus := (Env.base_eq (n := 48) rfl).trans pl.1
  have hb6 : ((h39 t).envAt k g st.data).base 6 = y.rows := (Env.base_eq (n := 48) rfl).trans pl.2.2.1
  have hb7 : ((h39 t).envAt k g st.data).base 7 = y.base := (Env.base_eq (n := 8) rfl).trans pl.2.2.2
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have v0 := load_of (env := (h39 t).envAt k g st.data) hb9 (o := 0) (by rw [hz]; exact w0)
  have v1 := load_of (env := (h39 t).envAt k g st.data) hb9 w1
  have v2 := load_of (env := (h39 t).envAt k g st.data) hb9 w2
  have vb := load_of (env := (h39 t).envAt k g st.data) hb7 (o := 0) (by rw [hz]; exact u4)
  have vt := load_of (env := (h39 t).envAt k g st.data) hb4 u1
  have vr := load_of (env := (h39 t).envAt k g st.data) hb6 u3
  refine At2.walk hp hA (cuts := []) (jt := J) hw ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have ebase : ((h39 t).envAt k g st.data).base 0 = (pm rt S σ m gv r0).base :=
    Env.base_eq (env := (h39 t).envAt k g st.data) hb0
  have rdi : reg st1.data .rdi = off (pm rt S σ m gv r0).base 120 := reg_ptr hm 120 rg1 ebase
  have rdx : reg st1.data .rdx = off (pm rt S σ m gv r0).base 88 := reg_ptr hm 88 rg2 ebase
  have rsi : (reg st1.data .rsi).toNat = globalColumnBases.getD t 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rg3]
    exact vb
  have hhd : HdrAt st1.data.dmem (reg st1.data .rdx) cap p cs.length := by
    rw [rdx]
    refine ⟨?_, ?_, ?_⟩
    · rw [← v0]
      exact wrote_word hm hb0 wd1
    · rw [off_off, ← v1]
      exact wrote_word hm hb0 wd2
    · rw [off_off, ← v2]
      exact wrote_word hm hb0 wd3
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have s4' : (pm rt S σ m gv r0).base.toNat = (rspOf m).toNat - 208 := s4
  have s1' : S ≤ (rspOf m).toNat := s1
  have hne : ∀ o, o + 24 ≤ 208 → (off (pm rt S σ m gv r0).base o).toNat = (pm rt S σ m gv r0).base.toNat + o :=
      fun o ho ↦
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hrest : L.Perm (hc ++ (hV ++ hT ++ x.blocks)) := by
    rw [hO.2.1]
    simp only [List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  have hop : blks 8 (h39 t) g = [x.blk bs.length, x.tup (css.length + 1)] := blks_open rfl gh
  have hslot : ∀ o, 8 ≤ o → o + 24 ≤ 208 → rspOf st1.data = (pm rt S σ m gv r0).base →
      NoWrap (off (pm rt S σ m gv r0).base o) 24 ∧ ∀ a, InRange (off (pm rt S σ m gv r0).base o) 24 a →
        (pm rt S σ m gv r0).Mine a ∧ ¬ scratchRet st1.data Sh a := fun o h8 ho hsp ↦
    C.slot_off hsp hS h8 ho (by decide)
  have hpart := hO.1.part (Nat.succ_pos _)
  refine (AtO.callC (B := c59) (Stp := Stp) (Sc := Sh) (gv := hc) (rest := hV ++ hT ++ x.blocks)
    (bl' := fun _ _ ↦ L)
    (P' := fun _ ↦ MadeP y x L bs ⟨ka, ro, cs.map (offsetCoord (globalColumnBases.getD t 0))⟩ css hV hc hT)
    C hA hm hpc (hoff (globalColumnBases.getD t 0) cs hc) okC ckC hS hrest (fun a ha ↦ ?_) (fun hsp b hb' ↦ ?_) ?_
    (fun a ha ↦ ?_) (fun σ' H hsp ↦ ?_) fun σ' came d2 H hpost ↦ ?_).mono fun _ h ↦
      h.imp_left fun ⟨_, g', h⟩ ↦ ⟨g', h⟩
  · rw [hop] at ha
    obtain ⟨b, hb', h⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    refine inRegions_append.mpr (.inr (inRegions_append.mpr ?_))
    rcases hb' with rfl | rfl
    · exact .inl (hpart.1 a h)
    · exact .inr (hpart.2 a h)
  · simp only [objAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · rw [rdi]
      obtain ⟨n1, n2⟩ := hslot 120 (by decide) (by decide) hsp
      exact ⟨Nat.succ_pos 23, n1, fun a ha ↦ ⟨.inl (n2 a ha).1, (n2 a ha).2⟩⟩
    · rw [rdx]
      obtain ⟨n1, n2⟩ := hslot 88 (by decide) (by decide) hsp
      exact ⟨Nat.succ_pos 23, n1, fun a ha ↦ ⟨.inl (n2 a ha).1, (n2 a ha).2⟩⟩
  · simp only [objAt, List.map_cons, List.map_nil]
    refine List.pairwise_cons.mpr ⟨fun b hb' ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton] at hb'
    subst hb'
    simp only [rdi, rdx]
    unfold Apart
    rw [hne 120 (by decide), hne 88 (by decide)]
    omega
  · rw [inRegions_one, rdi] at ha
    have hx : InRange (off (pm rt S σ m gv r0).base 120) 24 a := ha
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hne 120 (by decide)]; omega), hne 120 (by decide)] at hx
    refine ⟨_, List.mem_singleton_self _, _, _, hb0, ?_, ?_⟩
    · show (pm rt S σ m gv r0).base.toNat + 120 ≤ a.toNat
      omega
    · show a.toNat < (pm rt S σ m gv r0).base.toNat + 144
      omega
  · obtain ⟨-, -, -, hbuf⟩ := H.box _ fun _ _ _ ↦ rfl
    refine ⟨⟨_, _, hhd, hbuf⟩, rsi, hok.1, hok.2, ?_⟩
    refine H.image C X.image hsp hS (fun a ha ↦ ?_) (fun a ha ↦ ?_) fun a ha ↦ ?_
    · obtain ⟨b, hb', h⟩ := ha
      exact ⟨b, List.mem_append_left gv hb', h⟩
    · obtain ⟨b, hb', h⟩ := ha
      exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'), h⟩
    · obtain ⟨b, hb', h⟩ := ha
      rcases List.mem_cons.mp hb' with rfl | hb'
      · rw [rdi] at h
        exact .inl ((hslot 120 (by decide) (by decide) hsp).2 a h).1
      rcases List.mem_cons.mp hb' with rfl | hb'
      · rw [rdx] at h
        exact .inl ((hslot 88 (by decide) (by decide) hsp).2 a h).1
      · exact .inr ((inRegions_perm hrest).mpr (inRegions_append.mpr (.inl ⟨b, hb', h⟩)))
  · obtain ⟨rfl, cap', p', hh1, hbuf'⟩ := hpost
    refine ⟨hrest, fun hs d hd ↦ ?_⟩
    obtain ⟨-, -, hO, -⟩ := H.box _ fun _ _ _ ↦ rfl
    have hsep := hO.1.sep (Nat.succ_pos _) H hO.2.1
    rw [hop] at hd
    have hsrc : ∀ y, InRegions (hV ++ hT ++ x.blocks) y → d2.dmem.get? y = st1.data.dmem.get? y := fun y hy ↦
      hs y hy fun ⟨q, hq, b, sz, hb', l1, l2⟩ ↦ by
        rw [List.mem_singleton] at hq
        subst hq
        rw [show ((h39 t).envAt k g st.data).regions[0]? = _ from hb0] at hb'
        cases hb'
        refine (C.mine (.inl ?_)).2.1 (H.block_byte ((inRegions_perm hrest).mpr (inRegions_append.mpr (.inr hy)))).2.2.2
        refine (NativeRustcX64.Sym.inRange_iff ?_).mpr ?_
        · show (pm rt S σ m gv r0).base.toNat + 208 ≤ _
          omega
        · show (pm rt S σ m gv r0).base.toNat ≤ _ ∧ _ < (pm rt S σ m gv r0).base.toNat + 208
          simp only at l1 l2
          omega
    have hD : Data x bs css hV hT d := by
      refine hO.2.2.move hO.1 ⟨fun a ha ↦ hsep.heap a ?_, hsep.q, hsep.p⟩ fun a ha h1 h2 ↦
        (hd a ?_ ?_).trans (hsrc a ha)
      · simp only [inRegions_append] at ha ⊢
        exact ha.imp_right .inr
      · exact (inRegions_perm hrest).mpr (inRegions_append.mpr (.inr ha))
      · rintro ⟨b, hb, h⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact h1 h
        · exact h2 h
    have hB : BufAt CoordE 32 d cap' p' (cs.map (offsetCoord (globalColumnBases.getD t 0))) came := by
      refine hbuf'.move coordE_movable fun a ha ↦ hd a ((inRegions_perm hrest).mpr (inRegions_append.mpr (.inl ha))) ?_
      have := hsep.heap a (by simp only [inRegions_append]; exact .inr (.inl ha))
      rintro ⟨b, hb, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact this.1 h
      · exact this.2 h
    rw [rdi] at hh1
    obtain ⟨z1, z2, z3⟩ := hh1
    rw [off_off] at z2 z3
    have hcap : (BitVec.ofNat 64 cap').toNat = cap' := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt z1.1]
    have hlen := Nat.mod_eq_of_lt z3.1
    rw [← BitVec.toNat_ofNat] at hlen
    have q1 : word d2.dmem (((h39 t).envAt k g st.data).base 0 + BitVec.ofNat 64 120) = BitVec.ofNat 64 cap' := by
      rw [ebase]
      exact word_res (hcap.symm ▸ z1)
    have q2 : word d2.dmem (((h39 t).envAt k g st.data).base 0 + BitVec.ofNat 64 128) = p' := by
      rw [ebase]
      exact word_res z2
    have q3 : word d2.dmem (((h39 t).envAt k g st.data).base 0 + BitVec.ofNat 64 136) =
        BitVec.ofNat 64 (cs.map (offsetCoord (globalColumnBases.getD t 0))).length := by
      rw [ebase]
      exact word_res (hlen.symm ▸ z3)
    refine ⟨pl, gh, ⟨hO.1, hO.2.1, hD⟩, ?_, ?_, vt, vr⟩
    · show BufAt CoordE 32 d (word d2.dmem (((h39 t).envAt k g st.data).base 0 + BitVec.ofNat 64 120)).toNat
        (word d2.dmem (((h39 t).envAt k g st.data).base 0 + BitVec.ofNat 64 128)) _ _
      rw [q1, q2, hcap]
      exact hB
    · show (word d2.dmem (((h39 t).envAt k g st.data).base 0 + BitVec.ofNat 64 136)).toNat = _
      rw [q3]
      exact hlen

/-- **The new block in its place**: the loop goes on, or ends. -/
theorem close_step (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok)
    (hA : AtO (pm rt S σ m gv r0) k 8 [1, 2] c59 (fun _ ↦ L) (MadeP y x L bs b css hV hc hT) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦
      (css = [] ∧ ∃ g', AtO (pm rt S σ m gv r0) k 8 [1, 2] c72 (fun _ ↦ L)
        (LoopP y x L (bs ++ [b]) css (hV ++ hc) hT) g' st1) ∨
      (css ≠ [] ∧ ∃ g', AtO (pm rt S σ m gv r0) k 8 [1, 2] c39 (fun _ ↦ L)
        (LoopP y x L (bs ++ [b]) css (hV ++ hc) hT) g' st1)) st := by
  obtain ⟨-, σ0, H0⟩ := hA.p
  obtain ⟨pl, gh, ⟨G, eL, -⟩, -⟩ := H0.box _ fun _ _ _ ↦ rfl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := gh
  have hr := G.hr
  have wp := G.wp
  have hcp := G.hp.1
  have hb8 : (c59.regions g)[8]? = some ((x.blk bs.length).1, 40) := by
    show some (g 41, 40) = _
    rw [g7]
  have hb8' : (c59.envAt k g st.data).base 8 = (x.blk bs.length).1 := Env.base_eq (n := 40) hb8
  have hb9 : (c59.envAt k g st.data).base 9 = (x.tup (css.length + 1)).1 := (Env.base_eq (n := 24) rfl).trans g6
  have e9 : (Sym.ptr 9 24).eval (c59.envAt k g st.data) = (x.tup css.length).1 := by
    show (c59.envAt k g st.data).base 9 + BitVec.ofInt 64 24 = _
    rw [hb9]
    show off (off x.p (24 * (x.n - (css.length + 1)))) 24 = off x.p (24 * (x.n - css.length))
    rw [off_off]
    congr 1
    omega
  have e8 : (Sym.ptr 8 40).eval (c59.envAt k g st.data) = (x.blk (bs ++ [b]).length).1 := by
    show (c59.envAt k g st.data).base 8 + BitVec.ofInt 64 40 = _
    rw [hb8']
    show off (off x.q (40 * bs.length)) 40 = off x.q (40 * (bs ++ [b]).length)
    rw [off_off, List.length_append]
    congr 1
  have hlen : (bs ++ [b]).length + css.length = bs.length + (css.length + 1) := by
    rw [List.length_append, List.length_singleton]
    omega
  have G' : Geo x (bs ++ [b]).length css.length := ⟨hlen ▸ G.hq, G.hc, G.hp, by omega, G.wq, G.wp⟩
  -- the edge, to each of the two cuts
  have fin : ∀ {B : Cut2} {st1 : MachineState}, (∀ g, blks 8 B g = []) →
      edgeOk2 σ59 c59 B 8 w59.S0 l59 = true → edgeCk 208 8 [1, 2] c59 B σ59 8 l59 = true →
      Match (c59.envAt k g st.data) w59.S0 st1.data → st1.pc = Host.addrOf (k + B.i) →
      ∃ g', AtO (pm rt S σ m gv r0) k 8 [1, 2] B (fun _ ↦ L) (LoopP y x L (bs ++ [b]) css (hV ++ hc) hT) g' st1 := by
    intro B st1 hbB ok ck hm hpc
    refine ⟨_, AtO.edge (B := B) (σs := σ59) C hA hm hpc ok ck fun σ' H ↦ ?_⟩
    rw [hbB]
    refine H.move .rfl opIn_nil fun d hd ↦ ?_
    have hd' : ∀ a, InRegions L a → d.get? a = st1.data.dmem.get? a := fun a ha ↦ hd a ha inRegions_nil
    obtain ⟨-, -, ⟨-, -, D1, D2⟩, B1, B2, B3, B4⟩ := H.box d fun a ha _ ↦ hd' a ha
    have hs : Same st1.data.dmem d (x.blk bs.length).1 (x.blk bs.length).1 40 := fun j hj ↦ hd' _ (by
      rw [eL]
      exact inRegions_append.mpr (.inr (inRegions_append.mpr (.inl ((G.part (Nat.succ_pos _)).1 _ (inRange_base hj))))))
    have W : ∀ o v, (⟨8, o, 8, v⟩ : Write) ∈ ([⟨8, 0, 8, .var 50⟩, ⟨8, 8, 8, .var 51⟩, ⟨8, 16, 8, .var 52⟩,
        ⟨8, 24, 8, .var 45⟩, ⟨8, 32, 8, .var 46⟩] : List Write) → o + 8 ≤ 40 →
        UsizeAt d (off (x.blk bs.length).1 o) (v.eval (c59.envAt k g st.data)).toNat := fun o v h ho ↦
      (hs.shift ho).usize (by decide) (leafWord (st := st) hm (List.all_eq_true.mp wd59 _ h) hb8)
    have W0 := W 0 (.var 50) (by simp) (by decide)
    rw [show off (x.blk bs.length).1 0 = (x.blk bs.length).1 from BitVec.add_zero _] at W0
    have hB : BlkAt d (x.blk bs.length).1 b hc := by
      refine blkAt_iff.mpr ⟨⟨_, _, ⟨W0, W 8 (.var 51) (by simp) (by decide), ?_⟩, B1⟩, ?_, ?_⟩
      · rw [← B2]
        exact W 16 (.var 52) (by simp) (by decide)
      · rw [← B3]
        exact W 24 (.var 45) (by simp) (by decide)
      · rw [← B4]
        exact W 32 (.var 46) (by simp) (by decide)
    refine ⟨pl, G', ⟨g1, g2, g3, g4, g5, e9, e8, ?_⟩, ?_, arrAt_append.mpr ⟨hV, hc, rfl, D1, arrAt_one hB⟩, D2⟩
    · show BinOp.apply .add .W64 (g 42) (BitVec.ofNat 64 1) = _
      rw [g8, List.length_append]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add, List.length_singleton]
    · rw [eL]
      simp only [List.append_assoc]
  have hz : ∀ {v : Bool}, SBool.eval (c59.envAt k g st.data) (.not (.cmp .eq .W64 (.ptr 9 24) (.var 26))) = v →
      (v = false ↔ css = []) := fun {v} h ↦ by
    simp only [SBool.eval, CmpOp.apply, low_W64] at h
    rw [← h, Bool.not_eq_false', beq_iff_eq, e9, show Sym.eval (c59.envAt k g st.data) (.var 26) = _ from g3,
      ← BitVec.toNat_inj, ← List.length_eq_zero_iff]
    show (off x.p (24 * (x.n - css.length))).toNat = (off x.p (24 * x.n)).toNat ↔ _
    rw [off, off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  exact At2.walk hp hA (cuts := [39, 72]) (jt := J) w59 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ (.inr ⟨fun h ↦ Bool.noConfusion ((hz hc0.1).mpr h),
        fin (fun _ ↦ rfl) ok5939 ck5939 hm hpc⟩),
      fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ (.inl ⟨(hz hc0.1).mp rfl, fin (fun _ ↦ rfl) ok5972 ck5972 hm hpc⟩), trivial⟩

/-- **The loop**: each tuple of `css` a block. -/
theorem loop (hp : Placed code k) (X : Ctx S σ m gv t ka ro y) (C : (pm rt S σ m gv r0).Ok) (hS : Sh + 208 ≤ S)
    (hoff : OffTo Stp rt Sh 2) :
    ∀ (css : List (List Coord)) (bs : List Block) (hV hT : List Blk) (g : Nat → BitVec 64) (st : MachineState),
      css ≠ [] → (∀ cs ∈ css, OffsOk (globalColumnBases.getD t 0) cs ∧ coordsHeight cs ≤ 2) →
      AtO (pm rt S σ m gv r0) k 8 [1, 2] c39 (fun _ ↦ L) (LoopP y x L bs css hV hT) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ hV' g', AtO (pm rt S σ m gv r0) k 8 [1, 2] c72 (fun _ ↦ L)
        (LoopP y x L (bs ++ tabBlocks t ka ro css) [] hV' []) g' st1) ∨ Stp st1) st
  | [], _, _, _, _, _, h, _, _ => absurd rfl h
  | cs :: css, bs, hV, hT, g, st, _, hok, hA => by
    obtain ⟨cap, p, hc, hT', w0, w1, w2, hG⟩ := open_step X C hA
    refine Eventually.bind (call_step hp X C hS hoff (hok cs List.mem_cons_self) w0 w1 w2 hG) fun st1 h ↦
      h.elim (fun ⟨g1, h1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
    have hl : ∀ css', bs ++ [⟨ka, ro, cs.map (offsetCoord (globalColumnBases.getD t 0))⟩] ++ tabBlocks t ka ro css' =
        bs ++ tabBlocks t ka ro (cs :: css') := fun _ ↦ List.append_assoc ..
    refine Eventually.bind (close_step hp C h1) fun st2 h ↦ ?_
    rcases h with ⟨rfl, g2, h2⟩ | ⟨hne, g2, h2⟩
    · obtain ⟨-, σ2, H2⟩ := h2.p
      have hn : hT' = [] := (H2.box _ fun _ _ _ ↦ rfl).2.2.2.2.2
      subst hn
      exact .done _ (.inl ⟨_, g2, h2⟩)
    · have := loop hp X C hS hoff css _ _ hT' g2 st2 hne (fun c hc ↦ hok c (List.mem_cons_of_mem _ hc)) h2
      rwa [hl] at this

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Extend
