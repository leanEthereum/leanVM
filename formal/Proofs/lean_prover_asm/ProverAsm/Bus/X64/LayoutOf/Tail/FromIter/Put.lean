module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Data
import ProverAsm.Heavy

/-!
# An element with its blocks goes to its place in a buffer

- `Rd.arr`: a buffer whose first elements are in place, beside what the code reads;
- `put_mem`, `leaf_put`: a leaf that stores the next element, whose blocks `hb` are the function's;
- `AtO.prm`: the same blocks in another order.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks off_off inRegions_append inRegions_one inRegions_nil inRegions_perm)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)

public section

/-- `x + 8 * (3 * y)`. -/
theorem x24_eq [Kraken.Labels] {env : Env} (x y : Sym) : (Sym.bin .add .W64 x (.bin .mul .W64 (.bin .add .W64 y
    (.bin .mul .W64 y (.lit 2))) (.lit 8))).eval env = off (x.eval env) (24 * (y.eval env).toNat) := by
  show BinOp.apply .add .W64 _ (BinOp.apply .mul .W64 (BinOp.apply .add .W64 _ (BinOp.apply .mul .W64 _
    (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [add_eq, mul_eq, add_eq, mul_eq, off]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

variable [Host] {z : Pm} {k s cap : Nat} {T : List Blk} {D : DataMem} {X h hb bl bl' : List Blk} {Qx : DataMem → Prop}
  {A B : Cut2} {G' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
  {σ : List (Nat × Sym)} {x : Sym} {p : BitVec 64} {α : Type} {E : Elem α} {xs : List α} {v : α}

/-- **The same blocks in another order.** -/
theorem AtO.prm {P : (Nat → BitVec 64) → DataMem → Prop} {wr : List Nat} {nb : Nat}
    (hA : AtO z k nb wr A (fun _ ↦ bl) P g st) (hp : bl'.Perm bl) (hop : blks nb A g = []) :
    AtO z k nb wr A (fun _ ↦ bl') P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p.1, hA.p.2.imp fun _ H ↦
    H.move hp (by rw [hop]; exact opIn_nil) fun d hd ↦ H.box d fun a ha hn ↦ hd a ((inRegions_perm hp).mpr ha) hn⟩

/-- **A buffer with its elements** beside what the code reads. -/
theorem Rd.arr (hE : Movable E s) (r : Rd z k T D X Qx) (h0 : 0 < cap) (hc : xs.length ≤ cap) :
    Rd z k T D ((p, s * cap) :: (h ++ X)) (fun d ↦ ArrAt E s d p xs h ∧ Qx d) where
  hp := r.hp
  hz := r.hz
  hF := r.hF
  hT := r.hT
  hL := by
    have h1 : Loc (h ++ bufB p s cap) [] fun d ↦ ArrAt E s d p xs h := by
      have h2 : Loc (h ++ bufB p s cap) [] fun d ↦ ArrAt E s d (off p (s * 0)) xs h :=
        loc_arr hE (by omega) (fun _ _ ↦ inRegions_nil) fun _ _ ↦ inRegions_nil
      rwa [Nat.mul_zero, show off p 0 = p from BitVec.add_zero p] at h2
    rw [bufB_ne (by omega)] at h1
    refine (h1.and r.hL).sub fun a ha ↦ ?_
    rw [inRegions_append, inRegions_append] at ha
    refine inRegions_append (l := [_]).mpr ?_
    rw [show InRegions (List.append h X) a = InRegions (h ++ X) a from rfl, inRegions_append]
    rcases ha with (ha | ha) | ha
    · exact .inr (.inl ha)
    · exact .inl ha
    · exact .inr (.inr ha)
  hD := fun d hd ↦ r.hD d hd.2
  hb := fun y hy ↦ inRegions_append (l := [_]).mpr (.inr (inRegions_append.mpr (.inr (r.hb y hy))))

/-- **The memory with one more element.** -/
theorem put_mem (hE : Movable E s) (hs : 0 < s) (r : Rd z k T D X Qx) (hc : xs.length < cap) {d0 d1 : DataMem}
    {op : List Blk} {P : DataMem → Prop} {ρ : RtState} {m : MachineData}
    (H : HeldO z ((p, s * cap) :: ((h ++ hb) ++ X)) op P ρ m)
    (hW : Was ((p, s * cap) :: ((h ++ hb) ++ X)) (off p (s * xs.length)) s d0 d1) (hQ : ArrAt E s d0 p xs h ∧ Qx d0)
    (hel : (∀ y, InRegions hb y → d1.get? y = d0.get? y) → E d1 (off p (s * xs.length)) v hb) :
    ArrAt E s d1 p (xs ++ [v]) (h ++ hb) ∧ Qx d1 := by
  obtain ⟨-, hlt, he, -, hap⟩ := place_apart (cap := cap) (i := xs.length) (s := s) H hc hs
  have hX : ∀ y, InRegions ((h ++ hb) ++ X) y → d1.get? y = d0.get? y := fun y hy ↦
    hW y (inRegions_append (l := [_]).mpr (.inr hy)) (hap y hy)
  have hle : s * xs.length + s ≤ s * cap := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
  refine ⟨arrAt_append.mpr ⟨h, hb, rfl, hQ.1.move hE (fun j hj ↦ ?_) fun y hy ↦
    hX y (inRegions_append.mpr (.inl (inRegions_append.mpr (.inl hy)))), arrAt_one (hel fun y hy ↦
      hX y (inRegions_append.mpr (.inl (inRegions_append.mpr (.inr hy)))))⟩,
    r.hL _ _ (fun a ha _ ↦ hX a (inRegions_append.mpr (.inr ha))) hQ.2⟩
  refine hW _ ⟨_, List.mem_cons_self, inRange_base (by omega)⟩ fun h ↦ ?_
  rw [NativeRustcX64.Sym.inRange_iff (by omega), he, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- **A leaf that stores an element** at the place after those in the buffer. -/
theorem leaf_put (hE : Movable E s) (hs : 0 < s) (r : Rd z k T D X Qx) (hc : xs.length < cap) (hl : A.rs.length = 4)
    (hB : B.rs.length = 4) {d0 : DataMem}
    (hA : AtF z k (pk A x 0 s) (fun _ ↦ (p, s * cap) :: ((h ++ hb) ++ X))
      (fun _ d ↦ Was ((p, s * cap) :: ((h ++ hb) ++ X)) (off p (s * xs.length)) s d0 d) g st)
    (h60 : g 60 = off p (s * xs.length)) (hm : Match ((pk A x 0 s).envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) (hck : wrOk 272 A B x 0 s σ Sy = true) (hQ : ArrAt E s d0 p xs h ∧ Qx d0)
    (hel : (∀ y, InRegions hb y → st1.data.dmem.get? y = d0.get? y) → E st1.data.dmem (off p (s * xs.length)) v hb)
    (hG : G' (gOf σ ((pk A x 0 s).envAt k g st.data))) :
    AtF z k B (fun _ ↦ (p, s * cap) :: ((h ++ hb) ++ X))
      (fun g d ↦ G' g ∧ (ArrAt E s d p (xs ++ [v]) (h ++ hb) ∧ Qx d))
      (gOf σ ((pk A x 0 s).envAt k g st.data)) st1 := by
  obtain ⟨-, ρ, H⟩ := hA.p
  exact pk_leaf r.hz hl hA h60 hm hpc (r.hF.symm ▸ hck) hB .rfl hG
    (Rd.arr (xs := xs ++ [v]) hE r (by omega) (by rw [List.length_append, List.length_singleton]; omega)).hL
      fun hW ↦ put_mem hE hs r hc H hW hQ hel

end

#guard_axioms leaf_put

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
