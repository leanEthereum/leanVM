module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Kit
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Elems
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Cuts
public import ProverAsm.Bus.X64.LayoutOf.Tail.NoGhost
import ProverAsm.Heavy

/-!
# The rules of the drops: what the code of a drop does again and again

Each rule has one check (`optCk`, `endCk`, `roundCk`) that runs the walks from its cuts and compares their leaves with
the shape that the rule needs. The state at a cut is a list of blocks, a fact `G` of the ghosts, and a fact `Q` of the
memory that depends on those blocks alone (`Loc`).

- `go_edge`, `go_free`: a leaf at a cut, and a call of `free`;
- `AtO.lrn`, `AtO.re`, `AtO.wk`: what is known at a cut;
- `opt_free`: the `free` of a `Vec`'s buffer, if its capacity is not `0`;
- `end_free`: the same as the last step, a tail call or a return;
- `go_call`: a call that only gives up blocks;
- `open_el`, `open_arr`: the element at a loop's head opens;
- `round_end`: the end of a round: the `free` of the element's own buffer, then the loop's end or its head.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks off_off live_apart inRegions_append inRegions_one
  inRegions_nil inRegions_perm)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- The test of a zero word. -/
abbrev tz (v : Sym) : SBool := .cmp .eq .W64 v (.lit 0)

/-- One less. -/
abbrev dec (j : Nat) : Sym := .bin .sub .W64 (.var j) (.lit 1)

/-- The check of a leaf at the cut `B`. -/
def toOk (F nb : Nat) (wr : List Nat) (A B : Cut2) (σ : List (Nat × Sym)) (Sy : SState) : Bool :=
  edgeOk2 σ A B nb Sy [(0, 0, F)] && edgeCk F nb wr A B σ nb [(0, 0, F)]

/-- The check of a call of `free` with `rdi` in RDI, which returns to `B`. -/
def freeOk (F nb : Nat) (wr : List Nat) (A B : Cut2) (Sy : SState) (rdi : Sym) : Bool :=
  callOk2 [] [] [] A B B.rs.length Sy [(0, 0, F)] [] [] && callCk F nb wr A B [] [] [] Sy [(0, 0, F)] [] &&
    decide (Sy.reg .rdi = some rdi)

/-- The check of `opt_free`: the capacity `v`, the pointer `rdi`; `B0` is the next cut with no buffer, `B` the one after
the call. -/
def optCk (code : List Directive) (cuts : List Nat) (F nb : Nat) (wr : List Nat) (A B0 B : Cut2) (v rdi : Sym) : Bool :=
  match run code (jumpTable code) cuts A.i A.S with
  | some [⟨[(c0, true)], S0, .at i0⟩, ⟨[(c1, false)], S1, .call l i1⟩] =>
    decide (c0 = tz v ∧ c1 = tz v ∧ i0 = B0.i ∧ i1 = B.i ∧ l = "free" ∧ A.ret = B.i) &&
      (toOk F nb wr A B0 [] S0 && freeOk F nb wr A B S1 rdi)
  | _ => false

/-- The check of a cut with one leaf, at the cut `B`. -/
def oneCk (code : List Directive) (cuts : List Nat) (F nb : Nat) (wr : List Nat) (A B : Cut2) (σ : List (Nat × Sym)) :
    Bool :=
  match run code (jumpTable code) cuts A.i A.S with
  | some [⟨[], S0, .at i⟩] => decide (i = B.i) && toOk F nb wr A B σ S0
  | _ => false

/-- The check of `end_free`. -/
def endCk (code : List Directive) (cuts : List Nat) (F nb : Nat) (wr : List Nat) (A : Cut2) (v rdi : Sym) : Bool :=
  match run code (jumpTable code) cuts A.i A.S with
  | some [⟨[(c0, true)], S0, .ret a⟩, ⟨[(c1, false)], S1, .out l⟩] =>
    decide (c0 = tz v ∧ c1 = tz v ∧ a = .var 16 ∧ l = "free" ∧ S1.reg .rdi = some rdi) &&
      (retCk F nb wr A S0 [(0, 0, F)] && tailCk F nb wr A S1 [(0, 0, F)])
  | _ => false

/-- The check of `round_end`: at `O` the element is open, `Fr` is after the `free` of its buffer, `E` is the loop's end
and `C` its head, which has the ghosts `σ`. -/
def roundCk (code : List Directive) (cuts : List Nat) (F nb : Nat) (wr : List Nat) (O Fr E C : Cut2)
    (σ : List (Nat × Sym)) (v rdi : Sym) : Bool :=
  (match run code (jumpTable code) cuts O.i O.S with
  | some [⟨[(d0, true), (c0, true)], S0, .at i0⟩, ⟨[(d1, false), (c1, true)], S1, .at i1⟩,
      ⟨[(c2, false)], S2, .call l i2⟩] =>
    decide (d0 = tz (dec 41) ∧ d1 = tz (dec 41) ∧ c0 = tz v ∧ c1 = tz v ∧ c2 = tz v ∧ i0 = E.i ∧ i1 = C.i ∧ i2 = Fr.i ∧
      l = "free" ∧ O.ret = Fr.i) &&
      (toOk F nb wr O E [] S0 && toOk F nb wr O C σ S1 && freeOk F nb wr O Fr S2 rdi)
  | _ => false) &&
  match run code (jumpTable code) cuts Fr.i Fr.S with
  | some [⟨[(d0, true)], S0, .at i0⟩, ⟨[(d1, false)], S1, .at i1⟩] =>
    decide (d0 = tz (dec 41) ∧ d1 = tz (dec 41) ∧ i0 = E.i ∧ i1 = C.i) &&
      (toOk F nb wr Fr E [] S0 && toOk F nb wr Fr C σ S1)
  | _ => false

/-- What the function did, at its return, with no block left. -/
def Fin [Host] (z : Pm) (st : MachineState) : Prop :=
  st.pc = retOf z.m0 ∧ rspOf st.data = rspOf z.m0 + 8#64 ∧ ∃ σ2,
    Eff z.rt z.S z.σ0 σ2 (InRegions z.wl) z.gv [] z.m0 st.data

end

public section

theorem tz_eval [Kraken.Labels] {env : Env} {v : Sym} {b : Bool} (h : (tz v).eval env = b) :
    (v.eval env).toNat = 0 ↔ b = true := by
  rw [← h]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq]
  rw [← BitVec.toNat_inj]
  exact Iff.rfl

/-- `null_test` for the number of a word. -/
theorem null_nat [Host] {env : Env} {x : Sym} {b : Bool} {n : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = b) (hn : (x.eval env).toNat = n) :
    n = 0 ↔ b = true := by
  have h0 := ProverAsm.Bus.X64.LayoutOf.Body.null_test x h
  generalize x.eval env = y at h0 hn
  subst hn
  rw [← h0]
  simp [BitVec.toNat_eq]

variable [Host] {z : Pm} {code : List Directive} {cuts : List Nat} {k nb Sr : Nat} {wr : List Nat}
  {A B B0 C E Fr O : Cut2}
  {bl bl' rest : List Blk} {G G' : (Nat → BitVec 64) → Prop} {Q Q' : DataMem → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {Sy : SState} {σ : List (Nat × Sym)} {v rdi : Sym} {q e p : BitVec 64} {n s c m cap i : Nat}

theorem AtO.fact (hA : AtO z k nb wr A (fun _ ↦ bl) (fun g d ↦ G g ∧ Q d) g st) : G g ∧ Q st.data.dmem := by
  obtain ⟨-, σ, H⟩ := hA.p
  exact H.box _ fun _ _ _ ↦ rfl

/-- **A weaker fact.** -/
theorem AtO.wk {bl : (Nat → BitVec 64) → List Blk} {P P' : (Nat → BitVec 64) → DataMem → Prop}
    (hA : AtO z k nb wr A bl P g st) (h : ∀ d, P g d → P' g d) : AtO z k nb wr A bl P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p.1, hA.p.2.imp fun _ H ↦
    ⟨H.df, H.hole, H.frame, H.live, H.new, H.opn, fun d hd ↦ h d (H.box d hd)⟩⟩

/-- The same blocks, as another list. -/
theorem AtO.bleq {P : (Nat → BitVec 64) → DataMem → Prop} (e : bl = bl') (hA : AtO z k nb wr A (fun _ ↦ bl) P g st) :
    AtO z k nb wr A (fun _ ↦ bl') P g st := e ▸ hA

/-- The words of a region are known. -/
theorem AtO.lrn {bl : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop}
    (hA : AtO z k nb wr A bl P g st) (r : Nat) (os : List Nat) {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, n))
    (ho : ∀ o ∈ os, o + 8 ≤ n) : AtO z k nb wr (Tail.lrn A r os) bl P g st :=
  AtO.learn hA (ldW r os) fun w hw ↦ by
    obtain ⟨o, h, rfl⟩ := List.mem_map.mp hw
    refine ⟨rfl, usizeAt_load fun i hi ↦ ?_⟩
    have hm := hA.wf.mapped r b n hb (o + i) (by have := ho o h; omega)
    rw [show (A.envAt k g st.data).base r = b from Env.base_eq (env := A.envAt k g st.data) hb, off, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact hm

/-- **Another fact** of the same blocks. -/
theorem AtO.re (hA : AtO z k nb wr A (fun _ ↦ bl) (fun g d ↦ G g ∧ Q d) g st) (h1 : Q' st.data.dmem)
    (h2 : Loc bl (blks nb A g) Q') : AtO z k nb wr A (fun _ ↦ bl) (fun g d ↦ G g ∧ Q' d) g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p.1, hA.p.2.imp fun _ H ↦
    ⟨H.df, H.hole, H.frame, H.live, H.new, H.opn, fun d hd ↦ ⟨(H.box d hd).1, h2 _ _ hd h1⟩⟩⟩

/-- **A leaf at the closed cut `B`.** -/
theorem go_edge (hz : z.Ok) (hA : AtO z k nb wr A (fun _ ↦ bl) (fun g d ↦ G g ∧ Q d) g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hck : toOk z.F nb wr A B σ Sy = true) (hB : ∀ g, blks nb B g = []) (hp : bl'.Perm bl)
    (hQ : Loc bl (blks nb A g) Q) (hG : G' (gOf σ (A.envAt k g st.data))) :
    AtO z k nb wr B (fun _ ↦ bl') (fun g d ↦ G' g ∧ Q d) (gOf σ (A.envAt k g st.data)) st1 := by
  rw [toOk, Bool.and_eq_true] at hck
  refine AtO.edge hz hA hm hpc hck.1 hck.2 fun σ' H ↦ ?_
  rw [hB]
  refine H.move hp opIn_nil fun d hd ↦ ⟨hG, ?_⟩
  exact hQ _ _ (fun a ha _ ↦ hd a ((inRegions_perm hp).mpr ha) inRegions_nil) (H.box _ fun _ _ _ ↦ rfl).2

/-- **A cut with one leaf**, at the closed cut `B`. -/
theorem one_step (hp : Placed code k) (hz : z.Ok) (hck : oneCk code cuts z.F nb wr A B σ = true)
    (hA : AtO z k nb wr A (fun _ ↦ bl) (fun g d ↦ G g ∧ Q d) g st) (hAb : ∀ g, blks nb A g = [])
    (hB : ∀ g, blks nb B g = []) (hQ : Loc bl [] Q) (hG : G' (gOf σ (A.envAt k g st.data))) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtO z k nb wr B (fun _ ↦ bl) (fun g d ↦ G' g ∧ Q d) g' st2) st := by
  unfold oneCk at hck
  split at hck
  · rename_i S0 i hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨rfl, h0⟩ := hck
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
      .done _ ⟨_, go_edge hz hA hm hpc h0 hB .rfl (by rw [hAb]; exact hQ) hG⟩, trivial⟩
  · cases hck

/-- **A call of `free`** on the block `(q, n)`. -/
theorem go_free (hz : z.Ok) (hA : AtO z k nb wr A (fun _ ↦ (q, n) :: rest) (fun g d ↦ G g ∧ Q d) g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hfree : FreeSpec z.rt Sr) (hSr : Sr + z.F ≤ z.S) (hck : freeOk z.F nb wr A B Sy rdi = true)
    (hr : rdi.eval (A.envAt k g st.data) = q) (hop : ∀ a, InRegions (blks nb A g) a → InRegions rest a)
    (hQ : Loc rest (blks nb A g) Q) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtO z k nb wr B (fun _ ↦ rest) (fun g d ↦ G g ∧ Q d) g' st2) st1 := by
  simp only [freeOk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨k1, k2⟩, k3⟩ := hck
  have hG := (AtO.fact hA).1
  refine (AtO.callC (Stp := fun _ ↦ False) (bl' := fun _ _ ↦ rest) (P' := fun _ g d ↦ G g ∧ Q d) (rest := rest) hz hA hm
    hpc (freeBlkTo hfree (q, n)) k1 k2 hSr .rfl hop (fun _ _ h ↦ nomatch h) .nil (fun a h ↦ (inRegions_nil h).elim)
    (fun σ' _ _ ↦ ?_) fun σ' came d2 H hc ↦ ?_).mono fun _ h ↦ h.elim (fun ⟨_, g', h⟩ ↦ ⟨g', h⟩) False.elim
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ k3]
    exact hr
  · have hc : came = [] := hc
    subst hc
    refine ⟨.rfl, fun hs d hd ↦ ⟨?_, ?_⟩⟩
    · rwa [show gC [] [] [] (A.envAt k g st.data) d2 = g from funext fun _ ↦ rfl]
    · refine hQ st1.data.dmem d (fun a ha hn ↦ (hd a ha hn).trans (hs a ha ?_)) (H.box _ fun _ _ _ ↦ rfl).2
      exact fun ⟨_, h, _⟩ ↦ nomatch h

/-- What a callee may read: the function's blocks that stay, and memory that nobody writes. -/
@[expose] def Rd (z : Pm) (rest : List Blk) (a : BitVec 64) : Prop :=
  (¬ z.Src a ∧ ¬ scratchRet z.m0 z.S a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∨
    InRegions rest a

/-- `HeldO.callOk` for ranges that the callee may read. -/
theorem callOkR {op gv ob : List Blk} {P : DataMem → Prop} {σ : RtState} {d : MachineData} (H : HeldO z bl op P σ d)
    (hz : z.Ok) (hsp : rspOf d = z.base) (hSc : Sr + z.F ≤ z.S) (hbl : bl.Perm (gv ++ rest))
    (hob : ∀ b ∈ ob, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → Rd z rest a)
    (hap : ob.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) : CallOk z.rt Sr σ ob gv d := by
  have hgv : ∀ {a}, InRegions gv a → InRegions bl a := fun h ↦ (inRegions_perm hbl).mpr (inRegions_append.mpr (.inl h))
  have hrs : ∀ {a}, InRegions rest a → InRegions bl a := fun h ↦
    (inRegions_perm hbl).mpr (inRegions_append.mpr (.inr h))
  have hst : ∀ {a}, scratchRet d Sr a → ¬ z.Src a := fun h ↦ (hz.stack_byte (hz.callee_stack hsp hSc h)).2.1
  refine ⟨H.rtPre hz hsp hSc, H.df, ⟨rest ++ z.r0, ?_⟩, fun b hb ↦ ?_, hap, fun a ha ↦
    ⟨fun h ↦ hst h (H.block_byte (hgv ha)).2.2.2, ?_⟩⟩
  · rw [← List.append_assoc]
    exact H.live.trans (hbl.append_right _)
  · obtain ⟨h1, h2, h3⟩ := hob b hb
    refine ⟨h1, h2, fun a ha ↦ (h3 a ha).elim (fun ⟨h4, h5, h6⟩ ↦ ⟨H.kept h4, fun h ↦ h4 (H.own h), fun h ↦
      h5 (hz.callee_stack hsp hSc h), h6⟩) fun h4 ↦ ?_⟩
    obtain ⟨h5, h6, h7, h8⟩ := H.block_byte (hrs h4)
    exact ⟨h5, h6, fun h ↦ hst h h8, h7⟩
  · rintro ⟨b, hb, h⟩
    rcases (hob b hb).2.2 a h with h' | h'
    · exact h'.1 (H.block_byte (hgv ha)).2.2.2
    · exact live_apart H.apart (H.live.trans (hbl.append_right _)) ha h'

/-- The check of a call that writes nothing. -/
@[expose] def goOk (F nb : Nat) (wr : List Nat) (A B : Cut2) (σ : List (Nat × Sym)) (Sy : SState) : Bool :=
  callOk2 σ [] [] A B B.rs.length Sy [(0, 0, F)] [] [] && callCk F nb wr A B σ [] [] Sy [(0, 0, F)] []

/-- **A call that only gives up the blocks `gv`.** -/
theorem go_call {Stp : MachineState → Prop} {l : Label} {ob : MachineData → List Blk} {gv : List Blk}
    {Pre : RtState → MachineData → Prop} {Q1 : DataMem → Prop} (hz : z.Ok)
    (hA : AtO z k nb wr A (fun _ ↦ gv ++ rest) (fun g d ↦ G g ∧ (Q1 d ∧ Q d)) g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hspec : CTo Stp z.rt Sr l ob (fun _ ↦ []) gv Pre fun _ came _ ↦ came = [])
    (hck : goOk z.F nb wr A B σ Sy = true) (hSr : Sr + z.F ≤ z.S)
    (hob : ∀ b ∈ ob st1.data, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → Rd z rest a)
    (hap : (ob st1.data).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hPre : ∀ σ, HeldO z (gv ++ rest) (blks nb A g) (fun d ↦ G g ∧ (Q1 d ∧ Q d)) σ st1.data → Pre σ st1.data)
    (hop : ∀ a, InRegions (blks nb A g) a → InRegions rest a)
    (hQ : Loc rest (blks nb A g) Q) (hG : G' (gOf σ (A.envAt k g st.data))) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k nb wr B (fun _ ↦ rest) (fun g d ↦ G' g ∧ Q d) g' st2) ∨
      Stp st2) st1 := by
  rw [goOk, Bool.and_eq_true] at hck
  refine (AtO.callT (τ := Unit) (bl' := fun _ _ ↦ rest) (P' := fun _ g d ↦ G' g ∧ Q d) (rest := rest) hz hA hm hpc hspec
    hck.1 hck.2 hSr hop (fun σ H _ hsp ↦ ⟨callOkR H hz hsp hSr .rfl hob hap, hPre σ H⟩)
    fun σ' d2 H hsp ⟨σ2, came, E, hc⟩ ↦ ?_).mono fun _ h ↦ h.imp_left fun ⟨_, h⟩ ↦ h
  have hc : came = [] := hc
  subst hc
  have hno : ∀ {a}, ¬ InLim (A.envAt k g st.data) [] a := fun ⟨_, h, _⟩ ↦ nomatch h
  refine ⟨(), σ2, gv, [], ⟨E.frame.mono (fun a h ↦ h.imp_right fun h ↦ (inRegions_nil h).elim) fun _ h ↦ h, E.saved,
    E.df, E.hole, E.live, E.new⟩, .rfl, .rfl, fun hs d hd ↦ ⟨?_, ?_⟩⟩
  · rwa [show gC σ [] [] (A.envAt k g st.data) d2 = gOf σ (A.envAt k g st.data) from funext fun _ ↦ rfl]
  · exact hQ st1.data.dmem d (fun a ha hn ↦ (hd a ha hn).trans (hs a ha hno)) (H.box _ fun _ _ _ ↦ rfl).2.2

/-- A constant added to an address. -/
theorem add_off {x : BitVec 64} {o : Nat} : BinOp.apply .add .W64 x (BitVec.ofNat 64 o) = off x o := by
  show ext .W64 (low .W64 _ + low .W64 _) = _
  rw [low_W64, low_W64, ext_W64]

theorem bufB_zero : bufB q s 0 = [] := rfl

theorem bufB_ne (h : c ≠ 0) : bufB q s c = [(q, s * c)] := by
  unfold bufB
  rw [ite_eq_right h]

/-- **The `free` of a `Vec`'s buffer** of `c` elements of `s` bytes at `q`, if it has one. -/
theorem opt_free (hp : Placed code k) (hz : z.Ok) (hfree : FreeSpec z.rt Sr) (hSr : Sr + z.F ≤ z.S)
    (hck : optCk code cuts z.F nb wr A B0 B v rdi = true)
    (hA : AtO z k nb wr A (fun _ ↦ bufB q s c ++ rest) (fun g d ↦ G g ∧ Q d) g st) (hAb : ∀ g, blks nb A g = [])
    (hB : ∀ g, blks nb B0 g = []) (hv : (v.eval (A.envAt k g st.data)).toNat = c)
    (hr : rdi.eval (A.envAt k g st.data) = q) (hQ : Loc rest [] Q) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k nb wr B0 (fun _ ↦ rest) (fun g d ↦ G g ∧ Q d) g' st2) ∨
      ∃ g', AtO z k nb wr B (fun _ ↦ rest) (fun g d ↦ G g ∧ Q d) g' st2) st := by
  unfold optCk at hck
  split at hck
  · rename_i c0 S0 i0 c1 S1 l i1 hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hret⟩, h0, h1⟩ := hck
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw
      ⟨trivial, congrArg (fun x ↦ (Host.addrOf (k + x)).toBitVec) hret, trivial⟩
      ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · have h : c = 0 := hv ▸ (tz_eval hc.1).mpr rfl
      subst h
      refine .inl ⟨_, go_edge (G' := G) (bl' := rest) hz hA hm hpc h0 hB .rfl (by rw [hAb]; exact hQ) ?_⟩
      rw [gOf_nil]
      exact (AtO.fact hA).1
    · have h : c ≠ 0 := fun h ↦ Bool.noConfusion ((tz_eval hc.1).mp (hv.trans h))
      rw [bufB_ne h] at hA
      exact (go_free hz hA hm hpc hfree hSr h1 hr (fun a ha ↦ by rw [hAb] at ha; exact (inRegions_nil ha).elim)
        (by rw [hAb]; exact hQ)).mono fun _ h ↦ .inr h
  · cases hck

/-- **The last `free`**, by a tail call, or the return. -/
theorem end_free (hp : Placed code k) (hz : z.Ok) (hfree : FreeSpec z.rt Sr) (hSr : Sr ≤ z.S)
    (hck : endCk code cuts z.F nb wr A v rdi = true)
    (hA : AtO z k nb wr A (fun _ ↦ bufB q s c) (fun g d ↦ G g ∧ Q d) g st)
    (hv : (v.eval (A.envAt k g st.data)).toNat = c) (hr : rdi.eval (A.envAt k g st.data) = q) :
    Eventually (step1 Host.exe) (Fin z) st := by
  unfold endCk at hck
  split at hck
  · rename_i c0 S0 a c1 S1 l hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨rfl, rfl, rfl, rfl, hreg⟩, h0, h1⟩ := hck
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · have h : c = 0 := hv ▸ (tz_eval hc.1).mpr rfl
      subst h
      obtain ⟨a1, a2, σ2, E, -⟩ := AtO.ret hz hA hm hpc h0
      exact ⟨a1, a2, σ2, E⟩
    · have h : c ≠ 0 := fun h ↦ Bool.noConfusion ((tz_eval hc.1).mp (hv.trans h))
      rw [bufB_ne h] at hA
      refine AtO.tailFree (rest := []) hz hA hm hpc hfree h1 hSr .rfl ?_
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hreg]
      exact hr
  · cases hck

/-- The place `i` of a buffer of the function is apart from its other blocks. -/
theorem el_apart {bl op : List Blk} {P : DataMem → Prop} {σ : RtState} {d : MachineData} (H : HeldO z bl op P σ d)
    (hp : bl.Perm ((p, 24 * cap) :: rest)) (hic : i < cap) : p.toNat + 24 * cap < 2 ^ 64 ∧
      (off p (24 * i)).toNat = p.toNat + 24 * i ∧ (∀ a, InRange (off p (24 * i)) 24 a → InRange p (24 * cap) a) ∧
      ∀ a, InRegions rest a → ¬ InRegions [(off p (24 * i), 24)] a := by
  have hl := H.block (b := (p, 24 * cap)) (hp.mem_iff.mpr List.mem_cons_self)
  have hlt : p.toNat + 24 * cap < 2 ^ 64 := (H.apart.2.2 _ hl).2.2.2.2.2
  have he : (off p (24 * i)).toNat = p.toNat + 24 * i := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hin : ∀ a, InRange (off p (24 * i)) 24 a → InRange p (24 * cap) a := fun a ha ↦ by
    rw [NativeRustcX64.Sym.inRange_iff (by omega), he] at ha
    exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
  exact ⟨hlt, he, hin, fun a ha h ↦ live_apart (l := [(p, 24 * cap)]) (l' := rest) (r := z.r0) H.apart
    (H.live.trans (hp.append_right _)) (inRegions_one.mpr (hin a (inRegions_one.mp h))) ha⟩

/-- **The element at the place `i` of a buffer opens.** What holds of the memory but for its 24 bytes is `Q'`. -/
theorem open_el (hz : z.Ok) (hA : AtO z k nb wr C (fun _ ↦ bl) (fun g d ↦ G g ∧ Q d) g st)
    (hck : toOk z.F nb wr C O σ C.S = true) (hi : C.i = O.i) (hO : ∀ g, blks nb O g = [(g 40, 24)])
    (hp : bl.Perm ((p, 24 * cap) :: rest)) (hic : i < cap)
    (h40 : gOf σ (C.envAt k g st.data) 40 = off p (24 * i)) (hG : G' (gOf σ (C.envAt k g st.data)))
    (h1 : Q' st.data.dmem) (h2 : Loc bl [(off p (24 * i), 24)] Q') :
    AtO z k nb wr O (fun _ ↦ bl) (fun g d ↦ G' g ∧ Q' d) (gOf σ (C.envAt k g st.data)) st := by
  rw [toOk, Bool.and_eq_true] at hck
  refine AtO.edge hz hA hA.m (hi ▸ hA.pc) hck.1 hck.2 fun σ' H ↦ ?_
  rw [hO, h40]
  obtain ⟨hlt, he, hin, -⟩ := el_apart H hp hic
  refine H.move .rfl ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩ fun d hd ↦ ⟨hG, h2 _ _ hd h1⟩
  rw [List.mem_singleton] at hr
  subst hr
  refine ⟨Nat.succ_pos 23, ?_, fun a ha ↦ (inRegions_perm hp).mpr ⟨_, List.mem_cons_self, hin a ha⟩⟩
  show (off p (24 * i)).toNat + 24 ≤ 2 ^ 64
  omega

/-- **The element at the place `i` of a `Vec`'s buffer opens**, its heap blocks `hx` first. The elements after it are
`xs`; `Q1` holds of its blocks and `T` of the blocks `rest`. -/
theorem open_arr {α : Type} {El : Elem α} (hE : Movable El 24) (hz : z.Ok) {hx h2 : List Blk} {xs : List α}
    {Q1 T : DataMem → Prop}
    (hA : AtO z k nb wr C (fun _ ↦ hx ++ h2 ++ (bufB p 24 cap ++ rest)) (fun g d ↦ G g ∧ Q d) g st)
    (hck : toOk z.F nb wr C O σ C.S = true) (hi : C.i = O.i) (hO : ∀ g, blks nb O g = [(g 40, 24)])
    (hic : i + 1 + xs.length ≤ cap) (h40 : gOf σ (C.envAt k g st.data) 40 = off p (24 * i))
    (hG : G' (gOf σ (C.envAt k g st.data))) (h1 : Q1 st.data.dmem) (l1 : Loc hx [] Q1)
    (h3 : ArrAt El 24 st.data.dmem (off (off p (24 * i)) 24) xs h2) (hT : T st.data.dmem) (lT : Loc rest [] T) :
    AtO z k nb wr O (fun _ ↦ hx ++ (h2 ++ (bufB p 24 cap ++ rest)))
      (fun g d ↦ G' g ∧ (Q1 d ∧ (ArrAt El 24 d (off p (24 * (i + 1))) xs h2 ∧ T d)))
      (gOf σ (C.envAt k g st.data)) st ∧
    Loc (h2 ++ (bufB p 24 cap ++ rest)) [(off p (24 * i), 24)]
      (fun d ↦ ArrAt El 24 d (off p (24 * (i + 1))) xs h2 ∧ T d) := by
  rw [List.append_assoc] at hA
  have hp : (hx ++ (h2 ++ (bufB p 24 cap ++ rest))).Perm ((p, 24 * cap) :: (hx ++ (h2 ++ rest))) := by
    rw [bufB_ne (by omega), List.singleton_append]
    exact (List.perm_middle.append_left hx).trans List.perm_middle
  obtain ⟨-, σ', H⟩ := hA.p
  obtain ⟨hlt, he, hin, hap⟩ := el_apart (i := i) H hp (by omega)
  have ha1 : ∀ a, InRegions hx a → ¬ InRegions [(off p (24 * i), 24)] a := fun a h ↦
    hap a (inRegions_append.mpr (.inl h))
  have ha2 : ∀ a, InRegions h2 a → ¬ InRegions [(off p (24 * i), 24)] a := fun a h ↦
    hap a (inRegions_append.mpr (.inr (inRegions_append.mpr (.inl h))))
  have ha3 : ∀ a, InRegions rest a → ¬ InRegions [(off p (24 * i), 24)] a := fun a h ↦
    hap a (inRegions_append.mpr (.inr (inRegions_append.mpr (.inr h))))
  have hloc : Loc (h2 ++ (bufB p 24 cap ++ rest)) [(off p (24 * i), 24)]
      (fun d ↦ ArrAt El 24 d (off p (24 * (i + 1))) xs h2 ∧ T d) := by
    rw [← List.append_assoc]
    refine (loc_arr hE hic ha2 fun j hj h ↦ ?_).and (lT.under ha3)
    have h : InRange (off p (24 * i)) 24 _ := inRegions_one.mp h
    have he' : (off p (24 * (i + 1))).toNat = p.toNat + 24 * (i + 1) :=
      NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by omega), he, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), he'] at h
    omega
  have e : off (off p (24 * i)) 24 = off p (24 * (i + 1)) := by rw [off_off, Nat.mul_succ]
  rw [e] at h3
  exact ⟨open_el hz hA hck hi hO hp (by omega) h40 hG ⟨h1, h3, hT⟩ ((l1.under ha1).and hloc), hloc⟩

theorem dec_nat {env : Env} (h : (env.vars 41).toNat = m + 1) : ((dec 41).eval env).toNat = m := by
  show (BinOp.apply .sub .W64 (env.vars 41) (BitVec.ofNat 64 1)).toNat = m
  rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.sub_toNat (by rw [h]; show 1 ≤ m + 1; omega), h]
  rfl

/-- **The end of a round** at the element at `e`, with its buffer of `c` elements of `s` bytes at `q`: `m` elements
remain. -/
theorem round_end (hp : Placed code k) (hz : z.Ok) (hfree : FreeSpec z.rt Sr) (hSr : Sr + z.F ≤ z.S)
    (hck : roundCk code cuts z.F nb wr O Fr E C σ v rdi = true)
    (hA : AtO z k nb wr O (fun _ ↦ bufB q s c ++ rest) (fun g d ↦ G g ∧ Q d) g st)
    (hO : ∀ g, blks nb O g = [(g 40, 24)]) (hF : ∀ g, blks nb Fr g = [(g 40, 24)]) (hE : ∀ g, blks nb E g = [])
    (hC : ∀ g, blks nb C g = []) (hv : (v.eval (O.envAt k g st.data)).toNat = c)
    (hr : rdi.eval (O.envAt k g st.data) = q) (hge : ∀ g, G g → g 40 = e ∧ (g 41).toNat = m + 1)
    (hsub : ∀ a, InRange e 24 a → InRegions rest a) (hQ : Loc rest [(e, 24)] Q)
    (hG : ∀ (A : Cut2) (g : Nat → BitVec 64) (d : MachineData), blks nb A g = [(g 40, 24)] → G g →
      (A.envAt k g d).base nb = g 40 → G' (gOf σ (A.envAt k g d))) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (m = 0 ∧ ∃ g', AtO z k nb wr E (fun _ ↦ rest) (fun g d ↦ G g ∧ Q d) g' st2) ∨
      (m ≠ 0 ∧ ∃ g', AtO z k nb wr C (fun _ ↦ rest) (fun g d ↦ G' g ∧ Q d) g' st2)) st := by
  have hbase : ∀ {A : Cut2} {g : Nat → BitVec 64} {d : MachineData}, blks nb A g = [(g 40, 24)] →
      (A.envAt k g d).base nb = g 40 := fun {A g d} h ↦ by
    refine Env.base_eq (env := A.envAt k g d) (n := 24) ?_
    show (A.regions g)[nb]? = _
    have h1 : ((A.regions g).drop nb)[0]? = some (g 40, 24) := by
      rw [show (A.regions g).drop nb = _ from h]
      rfl
    rwa [List.getElem?_drop, Nat.add_zero] at h1
  simp only [roundCk, Bool.and_eq_true] at hck
  obtain ⟨ck1, ck2⟩ := hck
  -- after the element's own buffer
  have key : ∀ {st : MachineState}, (∃ g, AtO z k nb wr Fr (fun _ ↦ rest) (fun g d ↦ G g ∧ Q d) g st) →
      Eventually (step1 Host.exe) (fun st2 ↦
        (m = 0 ∧ ∃ g', AtO z k nb wr E (fun _ ↦ rest) (fun g d ↦ G g ∧ Q d) g' st2) ∨
        (m ≠ 0 ∧ ∃ g', AtO z k nb wr C (fun _ ↦ rest) (fun g d ↦ G' g ∧ Q d) g' st2)) st := fun {st} ⟨g, hA⟩ ↦ by
    have hGg := (AtO.fact hA).1
    obtain ⟨g1, g2⟩ := hge g hGg
    have hd := dec_nat (env := Fr.envAt k g st.data) g2
    have hQ' : Loc rest (blks nb Fr g) Q := by rw [hF, g1]; exact hQ
    split at ck2
    · rename_i d0 S0 i0 d1 S1 i1 hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ck2
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, h0, h1⟩ := ck2
      refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial, trivial⟩
        ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨hd ▸ (tz_eval hc.1).mpr rfl, ?_⟩),
          fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨fun h ↦ Bool.noConfusion ((tz_eval hc.1).mp (hd.trans h)), ?_⟩),
          trivial⟩
      · exact ⟨_, go_edge (G' := G) hz hA hm hpc h0 hE .rfl hQ' (by rw [gOf_nil]; exact hGg)⟩
      · exact ⟨_, go_edge (G' := G') hz hA hm hpc h1 hC .rfl hQ' (hG Fr g st.data (hF g) hGg (hbase (hF g)))⟩
    · cases ck2
  have hGg := (AtO.fact hA).1
  obtain ⟨g1, g2⟩ := hge g hGg
  have hd := dec_nat (env := O.envAt k g st.data) g2
  have hQ' : Loc rest (blks nb O g) Q := by rw [hO, g1]; exact hQ
  split at ck1
  · rename_i d0 c0 S0 i0 d1 c1 S1 i1 c2 S2 l i2 hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ck1
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hret⟩, ⟨h0, h1⟩, h2⟩ := ck1
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw
      ⟨trivial, trivial, congrArg (fun x ↦ (Host.addrOf (k + x)).toBitVec) hret, trivial⟩
      ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨hd ▸ (tz_eval hc.1).mpr rfl, ?_⟩),
        fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨fun h ↦ Bool.noConfusion ((tz_eval hc.1).mp (hd.trans h)), ?_⟩),
        fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · have h : c = 0 := hv ▸ (tz_eval hc.2.1).mpr rfl
      subst h
      exact ⟨_, go_edge (G' := G) (bl' := rest) hz hA hm hpc h0 hE .rfl hQ' (by rw [gOf_nil]; exact hGg)⟩
    · have h : c = 0 := hv ▸ (tz_eval hc.2.1).mpr rfl
      subst h
      exact ⟨_, go_edge (G' := G') (bl' := rest) hz hA hm hpc h1 hC .rfl hQ'
        (hG O g st.data (hO g) hGg (hbase (hO g)))⟩
    · have h : c ≠ 0 := fun h ↦ Bool.noConfusion ((tz_eval hc.1).mp (hv.trans h))
      rw [bufB_ne h] at hA
      refine Eventually.bind (go_free (B := Fr) hz hA hm hpc hfree hSr h2 hr (fun a ha ↦ ?_) hQ') fun st2 h ↦ key h
      rw [hO, g1] at ha
      exact hsub a (inRegions_one.mp ha)
  · cases ck1

end

#guard_axioms opt_free
#guard_axioms end_free
#guard_axioms go_call
#guard_axioms open_arr
#guard_axioms round_end

end ProverAsm.Bus.X64.LayoutOf.Tail
