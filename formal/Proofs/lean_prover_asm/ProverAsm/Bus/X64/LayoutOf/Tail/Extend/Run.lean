module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Extend.Round
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Kit
import ProverAsm.Heavy

/-!
# `extend_trusted` meets its contract

`extTo`: `ExtTo Stp rt S`, from the placed code, `do_reserve_and_handle`'s contract with the bound of the new capacity
(`ResCapTo`), `offset_coords`' contract and `free`'s. The function takes 208 bytes of stack. It has no stop of its own.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.RawVec (ReservePreFor GrownPost coreReserveSym)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Fn.Off (OffTo)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk BlkAt Eff blks SpecTo Al8 inRegions_append inRegions_perm inRegions_one
  inRegions_nil Same leafWord off_off)
open ProverAsm.Runtime.X64.Reserve (newCap)
open ProverX64V3Clmul.Bus.LeafBlockMap
open LeanVM.Protocol.Verifier (globalColumnBases)

@[expose] public section

/-- **`do_reserve_and_handle`'s contract with the bound of the new capacity**: as `ResTo`, and the new capacity is at
most `newCap`. -/
def ResCapTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S n : Nat) : Prop :=
  ∀ σ h, SpecTo Stp (Kraken.label! coreReserveSym)
    (fun m ↦ ReservePreFor n 8 true rt S σ h m ∧ (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 64 ∧
      n * newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat n + 8 ≤ 2 ^ 63)
    fun m m' ↦ GrownPost n 8 rt S σ h (fun c ↦ (reg m .rsi).toNat + (reg m .rdx).toNat ≤ c ∧
      c ≤ newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat n) (reg m .rsi).toNat m m'

/-- The ghosts of the entry: the iterator's words and the `Vec`'s, its capacity `jc` and its pointer `jp`. -/
def Gi (y : ExtRefs) (x : Bufs) (m jc jp : Nat) (g : Nat → BitVec 64) : Prop :=
  Pl y g ∧ g 24 = x.p ∧ g 25 = BitVec.ofNat 64 x.cap ∧ g 26 = off x.p (24 * x.n) ∧ g 29 = x.p ∧
    g 32 = BitVec.ofNat 64 m ∧ g jc = BitVec.ofNat 64 x.c ∧ g jp = x.q

/-- At the entry and after the growth. -/
def StartP (y : ExtRefs) (x : Bufs) (bs : List Block) (css : List (List Coord)) (h1 h2 : List Blk) (jc jp : Nat)
    (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Gi y x bs.length jc jp g ∧ x.n = css.length ∧ HdrOk x.cap x.p x.n ∧ HdrOk x.c x.q bs.length ∧ x.c ≤ blkCap ∧
    ArrAt BlkAt 40 d x.q bs h1 ∧ ArrAt TupE 24 d x.p css h2

/-- The end: the iterator's buffer is free. -/
def DoneP (x : Bufs) (L : List Blk) (bs : List Block) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  g 30 = BitVec.ofNat 64 x.c ∧ g 31 = x.q ∧ g 42 = BitVec.ofNat 64 bs.length ∧ x.c ≤ blkCap ∧
    BufAt BlkAt 40 d x.c x.q bs L

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sh Sr Sf k t ka ro : Nat} {σ σ' : RtState}
  {m : MachineData} {gv r0 L hV h1 h2 op : List Blk} {y : ExtRefs} {x : Bufs} {bs : List Block}
  {css : List (List Coord)} {g : Nat → BitVec 64} {st : MachineState} {d d' : DataMem} {P : DataMem → Prop}

/-- **From the loop's end to the return.** -/
theorem end_step (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (hS : Sf + 208 ≤ S) (hfree : FreeSpec rt Sf)
    (hA : AtO (pm rt S σ m gv r0) k 8 [1, 2] c72 (fun _ ↦ L) (LoopP y x L bs [] hV []) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (st1.pc = retOf m ∧ rspOf st1.data = rspOf m + 8#64 ∧ ∃ σ2 came,
      Eff rt S σ σ2 (InRegions [(reg m .rdi, 24), (reg m .rsi, 64)]) gv came m st1.data ∧
        VecC BlkAt 40 blkCap st1.data.dmem (reg m .rdi) bs came) ∨ Stp st1) st := by
  obtain ⟨-, σ0, H0⟩ := hA.p
  obtain ⟨-, G, gh, eL, -, -⟩ := H0.box _ fun _ _ _ ↦ rfl
  have hc64 : x.c < 2 ^ 64 := Nat.lt_trans G.hq.2.1 (by decide)
  have hp64 : x.cap < 2 ^ 64 := Nat.lt_trans G.hp.2.1 (by decide)
  have hlt : bs.length < 2 ^ 64 := by
    have := G.hq.1
    omega
  -- the state at 78
  have hD : ∀ {d d' : DataMem}, (∀ a, InRegions (hV ++ bufB x.q 40 x.c) a → d'.get? a = d.get? a) →
      LoopP y x L bs [] hV [] g d → DoneP x (hV ++ bufB x.q 40 x.c) bs g d' := fun {d d'} hs ⟨_, _, gh, _, D1, _⟩ ↦ by
    have hb : BufAt BlkAt 40 d x.c x.q bs (hV ++ bufB x.q 40 x.c) := ⟨G.hq, hV, rfl, D1⟩
    exact ⟨gh.2.2.2.1, gh.2.2.2.2.1, gh.2.2.2.2.2.2.2, G.hc, hb.move blkE_movable hs⟩
  have hL : L.Perm (bufB x.p 24 x.cap ++ (hV ++ bufB x.q 40 x.c)) := by
    rw [eL, List.append_nil, Bufs.blocks, ← List.append_assoc]
    exact List.perm_append_comm
  refine Eventually.bind (p := fun st1 ↦ (∃ g', AtO (pm rt S σ m gv r0) k 8 [1, 2] c78 (fun _ ↦ hV ++ bufB x.q 40 x.c)
    (DoneP x (hV ++ bufB x.q 40 x.c) bs) g' st1) ∨ Stp st1) ?_ fun st1 h ↦ h.elim (fun ⟨g', hB⟩ ↦ ?_) fun h ↦
      .done _ (.inr h)
  · refine At2.walk hp hA (cuts := [78]) (jt := J) w72 ⟨trivial, rfl, trivial⟩
      ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨_, AtO.edge (B := c78) (σs := []) C hA hm hpc ok7278 ck7278
        fun σ' H ↦ ?_⟩),
        fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · have h0 : x.cap = 0 := by
        have := hc.1
        simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq] at this
        rw [show Sym.eval (c72.envAt k g st.data) (.var 25) = _ from gh.2.1] at this
        have := congrArg BitVec.toNat this
        rwa [ofNat_toNat' hp64] at this
      have hnil : bufB x.p 24 x.cap = [] := ite_eq_left h0
      rw [hnil, List.nil_append] at hL
      refine H.move hL.symm opIn_nil fun d hd ↦ hD (fun a ha ↦ hd a ha inRegions_nil) (H.box _ fun _ _ _ ↦ rfl)
    · have h0 : x.cap ≠ 0 := fun h0 ↦ by
        have := hc.1
        simp only [SBool.eval, CmpOp.apply, low_W64] at this
        rw [show Sym.eval (c72.envAt k g st.data) (.var 25) = _ from gh.2.1, h0] at this
        exact Bool.noConfusion (show true = false from this)
      have hone : bufB x.p 24 x.cap = [(x.p, 24 * x.cap)] := ite_eq_right h0
      rw [hone] at hL
      have hrdi : reg st1.data .rdi = x.p := (hm.regs .rdi _ rg72).trans gh.1
      refine (AtO.callC (B := c78) (Stp := Stp) (Sc := Sf) (gv := [(x.p, 24 * x.cap)]) (rest := hV ++ bufB x.q 40 x.c)
        (bl' := fun _ _ ↦ hV ++ bufB x.q 40 x.c) (P' := fun _ ↦ DoneP x (hV ++ bufB x.q 40 x.c) bs) C hA hm hpc
        (freeBlkTo hfree (x.p, 24 * x.cap))
        okF ckF hS hL (fun a ha ↦ (inRegions_nil ha).elim) (fun _ _ h ↦ nomatch h) .nil
        (fun a ha ↦ (inRegions_nil ha).elim) (fun _ _ _ ↦ hrdi) fun σ' came d2 H hpost ↦ ?_).mono fun _ h ↦
          h.imp_left fun ⟨_, g', h⟩ ↦ ⟨g', h⟩
      have hpost : came = [] := hpost
      subst hpost
      refine ⟨.rfl, fun hs d hd ↦ hD (fun a ha ↦ (hd a ha inRegions_nil).trans (hs a ha ?_)) (H.box _ fun _ _ _ ↦ rfl)⟩
      rintro ⟨_, h, _⟩
      exact nomatch h
  · refine At2.walk hp hB (cuts := []) (jt := J) w78 ⟨trivial, trivial⟩
      ⟨fun st2 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ?_), trivial⟩
    obtain ⟨a1, a2, σ2, E, H⟩ := AtO.ret C hB hm hpc ckE
    obtain ⟨g1, g2, g3, hcb, hb⟩ := H.box _ fun _ _ _ ↦ rfl
    have hb1 : (c78.regions g')[1]? = some (reg m .rdi, 24) := by
      show some (g' 5, 24) = _
      rw [show g' 5 = reg m .rdi from hB.fixed.regs .rdi]
    refine ⟨a1, a2, σ2, _, E, x.c, x.q, hcb, ⟨?_, ?_, ?_⟩, hb⟩
    · have := leafWord (st := st1) (r := 1) (o := 0) (v := .var 30) hm (List.all_eq_true.mp wd78 _ (by simp)) hb1
      rw [show off (reg m .rdi) 0 = reg m .rdi from BitVec.add_zero _,
        show Sym.eval (c78.envAt k g' st1.data) (.var 30) = _ from g1, ofNat_toNat' hc64] at this
      exact this
    · have := leafWord (st := st1) (r := 1) (o := 8) (v := .var 31) hm (List.all_eq_true.mp wd78 _ (by simp)) hb1
      rwa [show Sym.eval (c78.envAt k g' st1.data) (.var 31) = _ from g2] at this
    · have := leafWord (st := st1) (r := 1) (o := 16) (v := .var 42) hm (List.all_eq_true.mp wd78 _ (by simp)) hb1
      rwa [show Sym.eval (c78.envAt k g' st1.data) (.var 42) = _ from g3, ofNat_toNat' hlt] at this

/-- **From 19 to the loop's head or to its end**: there is place for all tuples. -/
theorem head_step (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok)
    (hroom : bs.length + css.length ≤ x.c)
    (hA : AtO (pm rt S σ m gv r0) k 8 [1, 2] c19 (fun _ ↦ h1 ++ h2 ++ x.blocks) (StartP y x bs css h1 h2 30 31) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦
      (css = [] ∧ ∃ g', AtO (pm rt S σ m gv r0) k 8 [1, 2] c72 (fun _ ↦ h1 ++ h2 ++ x.blocks)
        (LoopP y x (h1 ++ h2 ++ x.blocks) bs css h1 h2) g' st1) ∨
      (css ≠ [] ∧ ∃ g', AtO (pm rt S σ m gv r0) k 8 [1, 2] c39 (fun _ ↦ h1 ++ h2 ++ x.blocks)
        (LoopP y x (h1 ++ h2 ++ x.blocks) bs css h1 h2) g' st1)) st := by
  obtain ⟨-, σ0, H0⟩ := hA.p
  obtain ⟨⟨pl, g1, g2, g3, g4, g5, g6, g7⟩, hn, hh1, hh2, hc, -, -⟩ := H0.box _ fun _ _ _ ↦ rfl
  have hwb : ∀ (a : BitVec 64) (s c : Nat), 0 < s → (∀ b ∈ bufB a s c, b ∈ h1 ++ h2 ++ x.blocks) →
      a.toNat + s * c < 2 ^ 64 := fun a s c _ h ↦ by
    by_cases h0 : c = 0
    · rw [h0, Nat.mul_zero, Nat.add_zero]
      exact a.isLt
    · exact (H0.apart.2.2 _ (H0.block (h _ (mem_bufB (by omega))))).2.2.2.2.2
  have G : Geo x bs.length css.length := ⟨⟨hroom, hh2.2⟩, hc, hh1, by omega,
    hwb _ 40 _ (by decide) fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb),
    hwb _ 24 _ (by decide) fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)⟩
  have wp := G.wp
  have hcap := G.hp.1
  have hslot : slot0.eval (c19.envAt k g st.data) = (x.blk bs.length).1 := by
    show BinOp.apply .add .W64 (g 31) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 32)
      (BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
    rw [g5, g7]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    show _ = x.q + BitVec.ofNat 64 (40 * bs.length)
    congr 2
    omega
  have htup : (x.tup css.length).1 = x.p := by
    show off x.p (24 * (x.n - css.length)) = _
    rw [hn, Nat.sub_self]
    exact BitVec.add_zero _
  have fin : ∀ {B : Cut2} {Sy : SState} {st1 : MachineState}, (∀ g, blks 8 B g = []) →
      edgeOk2 σ19 c19 B 8 Sy [(0, 0, 208)] = true → edgeCk 208 8 [1, 2] c19 B σ19 8 [(0, 0, 208)] = true →
      Match (c19.envAt k g st.data) Sy st1.data → st1.pc = Host.addrOf (k + B.i) →
      ∃ g', AtO (pm rt S σ m gv r0) k 8 [1, 2] B (fun _ ↦ h1 ++ h2 ++ x.blocks)
        (LoopP y x (h1 ++ h2 ++ x.blocks) bs css h1 h2) g' st1 := by
    intro B Sy st1 hbB ok ck hm hpc
    refine ⟨_, AtO.edge (B := B) (σs := σ19) C hA hm hpc ok ck fun σ' H ↦ ?_⟩
    rw [hbB]
    refine H.move .rfl opIn_nil fun d hd ↦ ?_
    obtain ⟨-, -, -, -, -, D1, D2⟩ := H.box d fun a ha _ ↦ hd a ha inRegions_nil
    refine ⟨pl, G, ⟨g1, g2, g3, g6, g7, g4.trans htup.symm, hslot, g5⟩, rfl, D1, ?_⟩
    rw [show off x.p (24 * (x.n - css.length)) = x.p from htup]
    exact D2
  have hz : ∀ {v : Bool}, SBool.eval (c19.envAt k g st.data) (.cmp .eq .W64 (.var 29) (.var 26)) = v →
      (v = true ↔ css = []) := fun {v} h ↦ by
    simp only [SBool.eval, CmpOp.apply, low_W64] at h
    rw [← h, beq_iff_eq, show Sym.eval (c19.envAt k g st.data) (.var 29) = _ from g4,
      show Sym.eval (c19.envAt k g st.data) (.var 26) = _ from g3, ← BitVec.toNat_inj, ← List.length_eq_zero_iff]
    rw [off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  exact At2.walk hp hA (cuts := [39, 72]) (jt := J) w19 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ (.inl ⟨(hz hc0.1).mp rfl, fin (fun _ ↦ rfl) ok1972 ck1972 hm hpc⟩),
      fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ (.inr ⟨fun h ↦ Bool.noConfusion ((hz hc0.1).mpr h),
        fin (fun _ ↦ rfl) ok1939 ck1939 hm hpc⟩), trivial⟩

/-- **From 19 to the return.** -/
theorem tail_step (hp : Placed code k) (X : Ctx S σ m gv t ka ro y) (C : (pm rt S σ m gv r0).Ok) (hS : Sh + 208 ≤ S)
    (hSf : Sf + 208 ≤ S) (hoff : OffTo Stp rt Sh 2) (hfree : FreeSpec rt Sf) (hroom : bs.length + css.length ≤ x.c)
    (hok : ∀ cs ∈ css, OffsOk (globalColumnBases.getD t 0) cs ∧ coordsHeight cs ≤ 2)
    (hA : AtO (pm rt S σ m gv r0) k 8 [1, 2] c19 (fun _ ↦ h1 ++ h2 ++ x.blocks) (StartP y x bs css h1 h2 30 31) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (st1.pc = retOf m ∧ rspOf st1.data = rspOf m + 8#64 ∧ ∃ σ2 came,
      Eff rt S σ σ2 (InRegions [(reg m .rdi, 24), (reg m .rsi, 64)]) gv came m st1.data ∧
        VecC BlkAt 40 blkCap st1.data.dmem (reg m .rdi) (bs ++ tabBlocks t ka ro css) came) ∨ Stp st1) st := by
  refine Eventually.bind (head_step hp C hroom hA) fun st1 h ↦ ?_
  rcases h with ⟨rfl, g1, hB⟩ | ⟨hne, g1, hB⟩
  · obtain ⟨-, σ1, H1⟩ := hB.p
    have hn : h2 = [] := (H1.box _ fun _ _ _ ↦ rfl).2.2.2.2.2
    subst hn
    have := end_step (Stp := Stp) hp C hSf hfree hB
    rwa [show bs ++ tabBlocks t ka ro [] = bs from List.append_nil _]
  · refine Eventually.bind (loop hp X C hS hoff css bs h1 h2 g1 st1 hne hok hB) fun st2 h ↦
      h.elim (fun ⟨hV', g2, h2⟩ ↦ end_step hp C hSf hfree h2) fun h ↦ .done _ (.inr h)

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Extend
