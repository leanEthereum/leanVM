module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Term
import ProverAsm.Heavy

/-!
# A coordinate goes to its place in a buffer

`Rd.buf`: a buffer of `cap` coordinates, the first ones in place, beside what the code reads. `leaf_store`: a leaf that
stores the words 65 to 68 at the next place.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks off_off leafWord live_apart inRegions_append inRegions_one inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Model.Layout (Coord)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- The four words at a coordinate's place. -/
def cW : List Write := (List.range 4).map fun j ↦ ⟨4, 8 * j, 8, .var (65 + j)⟩

/-- The check of a leaf that stores them. -/
def stCk (A B : Cut2) (x : Sym) (σ : List (Nat × Sym)) (Sy : SState) : Bool :=
  wrOk 272 A B x 0 32 σ Sy && cW.all (wordOk [] [] (pk A x 0 32).toCut (pk A x 0 32).toCut Sy)

/-- The first coordinates of a buffer, and `Qr`. -/
def Bq (q : BitVec 64) (cs : List Coord) (Qr : DataMem → Prop) (d : DataMem) : Prop := ArrAt CoordE 32 d q cs [] ∧ Qr d

end

public section

variable [Host] {z : Pm} {k nb s cap i : Nat} {T : List Blk} {D : DataMem} {rest : List Blk} {Q Qr : DataMem → Prop}
  {A B : Cut2} {G' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
  {σ : List (Nat × Sym)} {x : Sym} {q : BitVec 64} {cs : List Coord} {c : Coord}

/-- A place of a block of the function, apart from its other blocks. -/
theorem place_apart {op : List Blk} {P : DataMem → Prop} {ρ : RtState} {d : MachineData}
    (H : HeldO z ((q, s * cap) :: rest) op P ρ d) (hic : i < cap) (hs : 0 < s) : q ≠ 0 ∧ q.toNat + s * cap < 2 ^ 64 ∧
      (off q (s * i)).toNat = q.toNat + s * i ∧ (∀ a, InRange (off q (s * i)) s a → InRange q (s * cap) a) ∧
      ∀ a, InRegions rest a → ¬ InRange (off q (s * i)) s a := by
  have hl := H.block (b := (q, s * cap)) List.mem_cons_self
  obtain ⟨-, -, h0, -, -, hlt⟩ := H.apart.2.2 _ hl
  have hlt : q.toNat + s * cap < 2 ^ 64 := hlt
  have hle : s * i + s ≤ s * cap := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hic
  have he : (off q (s * i)).toNat = q.toNat + s * i := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hin : ∀ a, InRange (off q (s * i)) s a → InRange q (s * cap) a := fun a ha ↦ by
    rw [NativeRustcX64.Sym.inRange_iff (by omega), he] at ha
    exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
  exact ⟨h0, hlt, he, hin, fun a ha h ↦ live_apart (l := [(q, s * cap)]) (l' := rest) (r := z.r0) H.apart
    H.live (inRegions_one.mpr (hin a h)) ha⟩

/-- **A buffer of coordinates** beside what the code reads. -/
theorem Rd.buf (r : Rd z k T D rest Qr) (h0 : 0 < cap) (hc : cs.length ≤ cap) :
    Rd z k T D ((q, 32 * cap) :: rest) (Bq q cs Qr) where
  hp := r.hp
  hz := r.hz
  hF := r.hF
  hT := r.hT
  hL := by
    have h1 : Loc ([] ++ bufB q 32 cap) [] fun d ↦ ArrAt CoordE 32 d q cs [] := loc_arr0 coordE_movable hc
    rw [bufB_ne (by omega)] at h1
    exact h1.and r.hL
  hD := fun d hd ↦ r.hD d hd.2
  hb := fun y hy ↦ inRegions_append (l := [_]).mpr (.inr (r.hb y hy))

/-- **A leaf that stores a coordinate** at the place after those in the buffer. -/
theorem leaf_store (r : Rd z k T D rest Qr) (hc : cs.length < cap) (hl : A.rs.length = 4) (hB : B.rs.length = 4)
    {d0 : DataMem} (hA : AtF z k (pk A x 0 32) (fun _ ↦ (q, 32 * cap) :: rest)
      (fun _ d ↦ Was ((q, 32 * cap) :: rest) (off q (32 * cs.length)) 32 d0 d) g st)
    (h60 : g 60 = off q (32 * cs.length)) (hm : Match ((pk A x 0 32).envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) (hck : stCk A B x σ Sy = true) (hQ : Bq q cs Qr d0)
    (hw : ∀ d, WOk c (g 65) (g 66) (g 67) (g 68) [] d) (hG : G' (gOf σ ((pk A x 0 32).envAt k g st.data))) :
    AtF z k B (fun _ ↦ (q, 32 * cap) :: rest) (fun g d ↦ G' g ∧ Bq q (cs ++ [c]) Qr d)
      (gOf σ ((pk A x 0 32).envAt k g st.data)) st1 := by
  rw [stCk, Bool.and_eq_true] at hck
  obtain ⟨-, ρ, H⟩ := hA.p
  obtain ⟨-, hlt, he, hin, hap⟩ := place_apart (cap := cap) (i := cs.length) (s := 32) H hc (by decide)
  refine pk_leaf r.hz hl hA h60 hm hpc (r.hF.symm ▸ hck.1) hB .rfl hG
    (r.buf (cs := cs ++ [c]) (by omega) (by rw [List.length_append, List.length_singleton]; omega)).hL fun hW ↦ ?_
  have hb : ((pk A x 0 32).regions g)[4]? = some (off q (32 * cs.length), 32) := by
    have h1 : (((pk A x 0 32).regions g).drop 4)[0]? = some (g 60, 32) := by
      rw [show ((pk A x 0 32).regions g).drop 4 = _ from blks_pk hl g]
      rfl
    rw [List.getElem?_drop, Nat.add_zero, h60] at h1
    exact h1
  have hwd : ∀ j < 4, UsizeAt st1.data.dmem (off (off q (32 * cs.length)) (8 * j)) (g (65 + j)).toNat := fun j hj ↦
    leafWord (st := st) (v := .var (65 + j)) hm (List.all_eq_true.mp hck.2 _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) hb
  have h0 := hwd 0 (by decide)
  rw [show off (off q (32 * cs.length)) (8 * 0) = _ from BitVec.add_zero _] at h0
  have hc1 : CoordE st1.data.dmem (off q (32 * cs.length)) c [] :=
    wOk_write (hw _) h0 (hwd 1 (by decide)) (hwd 2 (by decide)) (hwd 3 (by decide))
  refine ⟨arrAt_append.mpr ⟨[], [], rfl, hQ.1.move coordE_movable (fun j hj ↦ ?_) fun _ h ↦ (inRegions_nil h).elim,
    arrAt_one hc1⟩, r.hL _ _ (fun a ha _ ↦ hW a (inRegions_append (l := [_]).mpr (.inr ha)) (hap a ha)) hQ.2⟩
  refine hW _ ⟨_, List.mem_cons_self, inRange_base (by omega)⟩ fun h ↦ ?_
  rw [NativeRustcX64.Sym.inRange_iff (by omega), he, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at h
  omega

end

#guard_axioms Rd.buf
#guard_axioms leaf_store

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
