module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Extend.Run
import ProverAsm.Heavy

/-!
# `extend_trusted` from its entry

`start_step`: the entry cut, with the closure's places as read-only regions. `room_step`: the `Vec` has place for all
tuples, or `do_reserve_and_handle` grows it. `extTo`: the contract.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.RawVec (ReservePreFor GrownPost)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Fn.Off (OffTo)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk BlkAt Eff blks SpecTo Al8 vblk inRegions_append inRegions_perm inRegions_one
  inRegions_nil Same leafWord off_off)
open ProverAsm.Runtime.X64.Reserve (newCap)
open ProverX64V3Clmul.Bus.LeafBlockMap
open LeanVM.Protocol.Verifier (globalColumnBases)

@[expose] public section

/-- The iterator's words and the `Vec`'s, at the entry. -/
structure Words (y : ExtRefs) (x : Bufs) (l : Nat) (m : MachineData) : Prop where
  u0 : UsizeAt m.dmem (off (reg m .rsi) 0) x.p.toNat
  u1 : UsizeAt m.dmem (off (reg m .rsi) 8) x.p.toNat
  u2 : UsizeAt m.dmem (off (reg m .rsi) 16) x.cap
  u3 : UsizeAt m.dmem (off (reg m .rsi) 24) (off x.p (24 * x.n)).toNat
  u4 : UsizeAt m.dmem (off (reg m .rsi) 32) y.taus.toNat
  u5 : UsizeAt m.dmem (off (reg m .rsi) 40) y.t.toNat
  u6 : UsizeAt m.dmem (off (reg m .rsi) 48) y.rows.toNat
  u7 : UsizeAt m.dmem (off (reg m .rsi) 56) y.base.toNat
  v0 : UsizeAt m.dmem (off (reg m .rdi) 0) x.c
  v1 : UsizeAt m.dmem (off (reg m .rdi) 8) x.q.toNat
  v2 : UsizeAt m.dmem (off (reg m .rdi) 16) l

/-- What the heap holds at the entry. -/
def Heap (x : Bufs) (bs : List Block) (css : List (List Coord)) (h1 h2 : List Blk) (d : DataMem) : Prop :=
  ArrAt BlkAt 40 d x.q bs h1 ∧ ArrAt TupE 24 d x.p css h2

/-- After the growth: the new capacity is ghost 33, the new buffer ghost 34. -/
def GrewP (y : ExtRefs) (x : Bufs) (bs : List Block) (css : List (List Coord)) (h1 h2 : List Blk)
    (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  (Pl y g ∧ g 24 = x.p ∧ g 25 = BitVec.ofNat 64 x.cap ∧ g 26 = off x.p (24 * x.n) ∧ g 29 = x.p ∧
    g 32 = BitVec.ofNat 64 bs.length) ∧ bs.length + x.n ≤ (g 33).toNat ∧ (g 33).toNat ≤ blkCap ∧ Al8 (g 34) ∧
    Heap { x with q := g 34 } bs css h1 h2 d

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sh Sr Sf k t ka ro : Nat} {σ σ' : RtState}
  {m : MachineData} {gv r0 h1 h2 op : List Blk} {y : ExtRefs} {x : Bufs} {bs : List Block}
  {css : List (List Coord)} {g : Nat → BitVec 64} {st : MachineState} {d d' : DataMem} {P : DataMem → Prop}

/-- A place of the closure is a new read-only region. -/
theorem Ctx.new (X : Ctx S σ m gv t ka ro y) {a : BitVec 64} {n : Nat}
    (h : (a, n) ∈ [(y.taus, 48), (y.t, 8), (y.rows, 48), (y.base, 8)]) :
    0 < n ∧ NoWrap a n ∧ ∀ q, InRange a n q → (m.dmem.get? q).isSome ∧ ¬ (pm rt S σ m gv r0).Src q ∧
      ¬ scratchRet m S q ∧ ¬ InRegions (pm rt S σ m gv r0).wl q := by
  obtain ⟨p1, p2, p3⟩ := X.rdo _ h
  refine ⟨p1, p2, fun q hq ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := p3 q hq
  refine ⟨h1, ?_, h3, fun ⟨b, hb, h⟩ ↦
    h4 ⟨b, List.mem_append_left gv hb, h⟩⟩
  rintro (h | h | ⟨b, hb, h⟩)
  · exact h2 h
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome h1 h
  · exact h4 ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), h⟩

omit [Host] in
theorem Heap.move (hh1 : HdrOk x.c x.q bs.length) (hh2 : HdrOk x.cap x.p css.length) (h : Heap x bs css h1 h2 d)
    (hs : ∀ a, InRegions (h1 ++ bufB x.q 40 x.c ++ (h2 ++ bufB x.p 24 x.cap)) a → d'.get? a = d.get? a) :
    Heap x bs css h1 h2 d' := by
  have b1 : BufAt BlkAt 40 d x.c x.q bs (h1 ++ bufB x.q 40 x.c) := ⟨hh1, h1, rfl, h.1⟩
  have b2 : BufAt TupE 24 d x.cap x.p css (h2 ++ bufB x.p 24 x.cap) := ⟨hh2, h2, rfl, h.2⟩
  obtain ⟨-, h1', e1, c1⟩ := b1.move blkE_movable fun a ha ↦ hs a (inRegions_append.mpr (.inl ha))
  obtain ⟨-, h2', e2, c2⟩ := b2.move tupE_movable fun a ha ↦ hs a (inRegions_append.mpr (.inr ha))
  exact ⟨List.append_cancel_right e1 ▸ c1, List.append_cancel_right e2 ▸ c2⟩

/-- **The entry.** -/
theorem start_step (X : Ctx S σ m gv t ka ro y) (C : (pm rt S σ m gv r0).Ok)
    (hob : ObjOk (pm rt S σ m gv r0) [(.rdi, 24), (.rsi, 64)] [1, 2]) (hal : (rspOf m).toNat % 16 = 8)
    (W : Words y x bs.length m) (hgv : gv = h1 ++ bufB x.q 40 x.c ++ (h2 ++ bufB x.p 24 x.cap))
    (hn : x.n = css.length) (hh2 : HdrOk x.cap x.p x.n) (hh1 : HdrOk x.c x.q bs.length) (hc : x.c ≤ blkCap)
    (hD : Heap x bs css h1 h2 m.dmem) :
    ∃ g, AtO (pm rt S σ m gv r0) k 8 [1, 2] e0 (fun _ ↦ gv) (StartP y x bs css h1 h2 30 31) g
      ⟨m, Host.addrOf k⟩ := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have s1' : S ≤ (rspOf m).toNat := s1
  have s3' : 208 ≤ S := s3
  have s4' : (pm rt S σ m gv r0).base.toNat = (rspOf m).toNat - 208 := s4
  have hA0 := AtO.start (k := k) (syms := ["free"]) (ret := 96) (ro := []) (cs := []) (bd := [alignFactAt 0 88 16])
    (P := fun _ ↦ Heap x bs css h1 h2) C hob (by decide) (by simp [CstOk]) (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      refine align_ok (e := 4) (b := (pm rt S σ m gv r0).base) (Env.base_eq (n := 216) rfl) (by decide) ?_
      rw [off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega) (by show 8 ≤ 208; decide) fun d hd ↦ hD.move hh1 (hn ▸ hh2) fun a ha ↦ hd a (hgv ▸ ha)
  generalize hg0 : startG (pm rt S σ m gv r0) ["free"] [] = g0 at hA0
  have hb1 : (eS.envAt k g0 m).base 1 = reg m .rdi := by
    subst hg0
    exact Env.base_eq (n := 24) rfl
  have hb2 : (eS.envAt k g0 m).base 2 = reg m .rsi := by
    subst hg0
    exact Env.base_eq (n := 64) rfl
  have hmap : ∀ b ∈ objAt m [(.rdi, 24), (.rsi, 64)], ∀ o, o + 8 ≤ b.2 → ∀ i < 8,
      (m.dmem.get? (off b.1 o + BitVec.ofNat 64 i)).isSome := fun b hb o ho i hi ↦
    ((hob.each b hb).2.2 _ (by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_base (by omega))).1
  have hK : AtO (pm rt S σ m gv r0) k 4 [1, 2] eK (fun _ ↦ gv) (fun _ ↦ Heap x bs css h1 h2) g0
      ⟨m, Host.addrOf k⟩ := AtO.learn hA0 wK fun w hw ↦ by
    simp only [wK, List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · refine ⟨rfl, usizeAt_load (env := eS.envAt k g0 m) fun i hi ↦ ?_⟩
      rw [hb2]
      exact hmap (reg m .rsi, 64) (by simp [objAt]) (8 * j) (by show 8 * j + 8 ≤ 64; omega) i hi
    · refine ⟨rfl, usizeAt_load (env := eS.envAt k g0 m) fun i hi ↦ ?_⟩
      rw [hb1]
      exact hmap (reg m .rdi, 24) (by simp [objAt]) (8 * j) (by show 8 * j + 8 ≤ 24; omega) i hi
  have L1 : ∀ {o : Nat} {v : BitVec 64}, UsizeAt m.dmem (off (reg m .rdi) o) v.toNat →
      (Sym.load 1 o 8).eval (eK.envAt k g0 m) = v := fun h ↦
    BitVec.eq_of_toNat_eq (load_of (env := eK.envAt k g0 m) hb1 h)
  have L2 : ∀ {o : Nat} {v : BitVec 64}, UsizeAt m.dmem (off (reg m .rsi) o) v.toNat →
      (Sym.load 2 o 8).eval (eK.envAt k g0 m) = v := fun h ↦
    BitVec.eq_of_toNat_eq (load_of (env := eK.envAt k g0 m) hb2 h)
  have hN : ∀ {a : BitVec 64} {v : Nat}, UsizeAt m.dmem a v → UsizeAt m.dmem a (BitVec.ofNat 64 v).toNat := fun h ↦ by
    rwa [ofNat_toNat' h.1]
  have hk := ckO
  rw [Bool.and_eq_true] at hk
  have pl : Pl y (gOf σ0 (eK.envAt k g0 m)) := ⟨L2 W.u4, L2 W.u5, L2 W.u6, L2 W.u7⟩
  refine ⟨_, AtO.openRo (B := e0) (bl' := fun _ ↦ gv) (P' := StartP y x bs css h1 h2 30 31) C hK hK.m hK.pc hk.1 hk.2
    (fun r hr b n hb ↦ ?_) fun σ' H ↦ ?_⟩
  · have hr8 : r < 8 := regions_lt hb
    have hr' : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hr' with rfl | rfl | rfl | rfl
    · have hb' : some (gOf σ0 (eK.envAt k g0 m) 20, 48) = some (b, n) := hb
      cases hb'
      exact X.new (by rw [pl.1]; simp)
    · have hb' : some (gOf σ0 (eK.envAt k g0 m) 21, 8) = some (b, n) := hb
      cases hb'
      exact X.new (by rw [pl.2.1]; simp)
    · have hb' : some (gOf σ0 (eK.envAt k g0 m) 22, 48) = some (b, n) := hb
      cases hb'
      exact X.new (by rw [pl.2.2.1]; simp)
    · have hb' : some (gOf σ0 (eK.envAt k g0 m) 23, 8) = some (b, n) := hb
      cases hb'
      exact X.new (by rw [pl.2.2.2]; simp)
  · exact H.move .rfl opIn_nil fun d hd ↦ ⟨⟨pl, L2 W.u0, L2 (hN W.u2), L2 W.u3, L2 W.u1, L1 (hN W.v2), L1 (hN W.v0),
      L1 W.v1⟩, hn, hh2, hh1, hc, H.box d hd⟩

/-- The number of tuples, as the code finds it. -/
theorem cnt_eval {env : Env} {p : BitVec 64} {n : Nat} (h1 : env.vars 26 = off p (24 * n)) (h2 : env.vars 29 = p)
    (hn : n < 2 ^ 32) : cnt.eval env = BitVec.ofNat 64 n := by
  show BinOp.apply .mul .W64 (BitVec.ofNat 64 12297829382473034411) (BinOp.apply .shr .W64
    (BinOp.apply .sub .W64 (env.vars 26) (env.vars 29)) (BitVec.ofNat 64 3)) = _
  have e : env.vars 26 - env.vars 29 = BitVec.ofNat 64 (24 * n) := by
    rw [h1, h2, off, BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [BinOp.apply, low_W64, ext_W64, e]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 12297829382473034411 * ((BitVec.ofNat 64 (24 * n)) >>> 3)).toNat = _
  rw [BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := 24 * n) (by omega), show 24 * n / 2 ^ 3 = 3 * n by omega]
  show _ = n % 2 ^ 64
  omega

/-- **From the entry to the return.** -/
theorem run_step (hp : Placed code k) (X : Ctx S σ m gv t ka ro y) (C : (pm rt S σ m gv r0).Ok)
    (hob : ObjOk (pm rt S σ m gv r0) [(.rdi, 24), (.rsi, 64)] [1, 2]) (hS : Sh + 208 ≤ S)
    (hSf : Sf + 208 ≤ S) (hSr : Sr + 208 ≤ S) (hoff : OffTo Stp rt Sh 2) (hfree : FreeSpec rt Sf)
    (hres : ResCapTo Stp rt Sr 40) (hroom : bs.length + css.length ≤ 512)
    (hgv : gv = h1 ++ bufB x.q 40 x.c ++ (h2 ++ bufB x.p 24 x.cap))
    (hok : ∀ cs ∈ css, OffsOk (globalColumnBases.getD t 0) cs ∧ coordsHeight cs ≤ 2)
    (hA : AtO (pm rt S σ m gv r0) k 8 [1, 2] e0 (fun _ ↦ gv) (StartP y x bs css h1 h2 30 31) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (st1.pc = retOf m ∧ rspOf st1.data = rspOf m + 8#64 ∧ ∃ σ2 came,
      Eff rt S σ σ2 (InRegions [(reg m .rdi, 24), (reg m .rsi, 64)]) gv came m st1.data ∧
        VecC BlkAt 40 blkCap st1.data.dmem (reg m .rdi) (bs ++ tabBlocks t ka ro css) came) ∨ Stp st1) st := by
  obtain ⟨-, σ0, H0⟩ := hA.p
  obtain ⟨⟨pl, g1, g2, g3, g4, g5, g6, g7⟩, hn, hh2, hh1, hc, -⟩ := H0.box _ fun _ _ _ ↦ rfl
  have hc' : x.c ≤ 1024 := hc
  have hlc := hh1.1
  have hc64 : x.c < 2 ^ 64 := by omega
  have hct := cnt_eval (env := e0.envAt k g st.data) (n := x.n) g3 g4 (by omega)
  have hR : ((Sym.bin .sub .W64 (.var 30) (.var 32)).eval (e0.envAt k g st.data)).toNat = x.c - bs.length := by
    show (BinOp.apply .sub .W64 (g 30) (g 32)).toNat = _
    rw [g6, g5]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hz : ∀ {v : Bool}, SBool.eval (e0.envAt k g st.data) (.and (.not (.cmp .ult .W64 cnt
      (.bin .sub .W64 (.var 30) (.var 32)))) (.not (.cmp .eq .W64 cnt (.bin .sub .W64 (.var 30) (.var 32))))) = v →
      (v = true ↔ x.c < bs.length + x.n) := fun {v} h ↦ by
    simp only [SBool.eval, CmpOp.apply, low_W64] at h
    rw [← h, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', hct]
    have e1 : (BitVec.ofNat 64 x.n).toNat = x.n := ofNat_toNat' (by omega)
    rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, hR, e1]
    show decide ((BitVec.ofNat 64 x.n).toNat < _) = false ∧ _ ↔ _
    rw [hR, e1, decide_eq_false_iff_not]
    omega
  have hperm : gv.Perm (h1 ++ h2 ++ x.blocks) := by
    rw [hgv, Bufs.blocks]
    simp only [List.append_assoc]
    refine .append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  refine At2.walk hp hA (cuts := [19]) (jt := J) wE ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ ?_, trivial⟩
  swap
  · have hle : bs.length + css.length ≤ x.c := by
      have := (hz hc0.1)
      rw [← hn]
      by_contra h
      exact Bool.noConfusion (this.mpr (by omega))
    refine tail_step hp X C hS hSf hoff hfree hle hok (AtO.edge (B := c19) (σs := [])
      (bl' := fun _ ↦ h1 ++ h2 ++ x.blocks) (P' := StartP y x bs css h1 h2 30 31) C hA hm hpc ok19 ck19 fun σ' H ↦ ?_)
    exact H.move hperm.symm opIn_nil fun d hd ↦ H.box d fun a ha hn ↦ hd a ((inRegions_perm hperm).mp ha) hn
  have hgrow : x.c < bs.length + x.n := (hz hc0.1).mp rfl
  obtain ⟨r1, r2, r3, r4, r5⟩ := rgR
  have hb1 : (e0.regions g)[1]? = some (reg m .rdi, 24) := by
    show some (g 5, 24) = _
    rw [show g 5 = reg m .rdi from hA.fixed.regs .rdi]
  have ebase : (e0.envAt k g st.data).base 1 = reg m .rdi := Env.base_eq (env := e0.envAt k g st.data) hb1
  have hz0 : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have hrdi : reg st1.data .rdi = reg m .rdi := (reg_ptr hm 0 r1 ebase).trans (hz0 _)
  have hrsi : (reg st1.data .rsi).toNat = bs.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ r2, show Sym.eval (e0.envAt k g st.data) (.var 32) = _ from g5]
    exact ofNat_toNat' (by omega)
  have hrdx : (reg st1.data .rdx).toNat = x.n := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ r3, hct]
    exact ofNat_toNat' (by omega)
  have hrcx : (reg st1.data .rcx).toNat = 8 := by rw [show reg st1.data .rcx = _ from hm.regs .rcx _ r4]; rfl
  have hr8 : (reg st1.data .r8).toNat = 40 := by rw [show reg st1.data .r8 = _ from hm.regs .r8 _ r5]; rfl
  obtain ⟨-, hnv, hbv⟩ := hob.each (reg m .rdi, 24) List.mem_cons_self
  have hnv' : (reg m .rdi).toNat + 24 ≤ 2 ^ 64 := hnv
  have hsub : ∀ q, InRange (reg m .rdi) 16 q → InRange (reg m .rdi) 24 q := fun q hq ↦ by
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq ⊢
    omega
  have hmine : ∀ q, InRange (reg m .rdi) 16 q → (pm rt S σ m gv r0).Mine q := fun q hq ↦
    .inr ⟨(reg m .rdi, 24), List.mem_cons_self, hsub q hq⟩
  have hw3 : UsizeAt st1.data.dmem (reg m .rdi) x.c := by
    have := leafWord (st := st) (r := 1) (o := 0) (v := .var 30) hm (List.all_eq_true.mp wdR _ (by simp)) hb1
    rwa [hz0, show Sym.eval (e0.envAt k g st.data) (.var 30) = _ from g6, ofNat_toNat' hc64] at this
  have hwq : UsizeAt st1.data.dmem (off (reg m .rdi) 8) x.q.toNat := by
    have := leafWord (st := st) (r := 1) (o := 8) (v := .var 31) hm (List.all_eq_true.mp wdR _ (by simp)) hb1
    rwa [show Sym.eval (e0.envAt k g st.data) (.var 31) = _ from g7] at this
  have hbl : gv.Perm (vblk x.q 40 x.c ++ (h1 ++ (h2 ++ bufB x.p 24 x.cap))) := by
    rw [hgv]
    exact (List.perm_append_comm.append_right _).trans (.of_eq (List.append_assoc _ _ _))
  have hcap : (BitVec.ofNat 64 x.c).toNat = x.c := ofNat_toNat' hc64
  have hnc : newCap bs.length x.n x.c 40 ≤ 1024 ∧ bs.length + x.n ≤ newCap bs.length x.n x.c 40 := by
    unfold newCap
    simp only [show ¬ (40 = 1) by decide, ite_false]
    omega
  refine Eventually.bind (AtO.grown (B := c96) (n := 40) (keep := bs.length) (c := x.c) (r := 1) (o := 0) (jc := 33)
    (jp := 34) (q := x.q) (a := reg m .rdi) (rest := h1 ++ (h2 ++ bufB x.p 24 x.cap))
    (Pc := fun c ↦ bs.length + x.n ≤ c ∧ c ≤ newCap bs.length x.n (BitVec.ofNat 64 x.c).toNat 40)
    (bl' := fun g ↦ (g 34, 40 * (g 33).toNat) :: (h1 ++ (h2 ++ bufB x.p 24 x.cap))) (P' := GrewP y x bs css h1 h2)
    (Pre := fun σ' m' ↦ (ReservePreFor 40 8 true rt Sr σ' ⟨BitVec.ofNat 64 x.c, x.q⟩ m' ∧
      (reg m' .rsi).toNat + (reg m' .rdx).toNat < 2 ^ 64 ∧
      40 * newCap (reg m' .rsi).toNat (reg m' .rdx).toNat (BitVec.ofNat 64 x.c).toNat 40 + 8 ≤ 2 ^ 63) ∧
        (reg m' .rsi).toNat = bs.length ∧ (reg m' .rdx).toNat = x.n)
    C hA hm hpc (fun σ' m' hpre ↦ ?_) okR ckR hSr (by decide) hrdi (by rw [ebase]; exact BitVec.add_zero _)
    (fun q ↦ ?_) hc64 (fun c h ↦ by omega) hmine hbl (fun q hq ↦ (inRegions_nil hq).elim) (fun σ' H hrt hsp ↦ ?_)
    (fun d2 ↦ rfl) fun d2 d hcp hsz hal hby hrs ↦ ?_) fun st2 h ↦ h.elim (fun ⟨g', hB⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  · refine (hres σ' _ m' hpre.1).mono fun st2 hs ↦ hs.imp_left fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, ?_⟩
    simp only [hpre.2.1, hpre.2.2] at a3
    exact a3
  · constructor
    · rintro ⟨x', hx', b, sz, hb, a1, a2⟩
      rw [List.mem_singleton] at hx'
      subst hx'
      rw [show (e0.envAt k g st.data).regions[1]? = _ from hb1] at hb
      cases hb
      simp only at a1 a2
      exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
    · intro hx
      rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
      exact ⟨_, List.mem_singleton_self _, _, _, hb1, by simp only; omega, by simp only; omega⟩
  · have hoff' : ∀ q, InRange (reg m .rdi) 16 q → ¬ scratchRet st1.data Sr q := fun q hq hs ↦
      (hbv q (hsub q hq)).2.2.1 (C.callee_stack hsp hSr hs)
    obtain ⟨p1, p2, p3, p4, p5⟩ := H.rawPre C hsp hSr (by show 8 ≤ 208; decide) (c := x.c) (n := 40) (a := reg m .rdi)
      (by unfold NoWrap; omega) (fun q hq ↦ ⟨hmine q hq, hoff' q hq⟩) hw3 hwq fun b hb ↦
        hbl.mem_iff.mpr (List.mem_append_left _ hb)
    refine ⟨⟨⟨H.df, hrt, by rw [hrdi]; exact p1, by rw [hrsi, hcap]; exact hlc, p2, fun _ ↦ ⟨hrcx, hr8⟩, ?_, ?_, ?_⟩,
      ?_, ?_⟩, hrsi, hrdx⟩
    · rw [hrdi]
      exact p3
    · rw [hrdi]
      exact p4
    · rw [hrdi]
      exact p5
    · omega
    · rw [hrsi, hrdx, hcap]
      omega
  · obtain ⟨σ1, H⟩ := hA.p.2
    have hH := hA.leaf C rs0 (lim := [(0, 0, 208)]) lm0 (by
      have := okR
      simp only [callOk2, Bool.and_eq_true] at this
      exact this.1.1.1.1.2) hm H
    obtain ⟨-, -, -, -, -, D1, D2⟩ := hH.box _ fun _ _ _ ↦ rfl
    rw [hcap] at hcp
    refine ⟨⟨pl, g1, g2, g3, g4, g5⟩, hcp.1, hcp.2.trans hnc.1, hal, D1.move blkE_movable (fun i hi ↦ ?_) (fun a ha ↦
      hrs a (inRegions_append.mpr (.inl ha)) inRegions_nil), D2.move tupE_movable (fun i hi ↦ ?_) fun a ha ↦
        hrs a (inRegions_append.mpr (.inr (inRegions_append.mpr (.inl ha)))) inRegions_nil⟩
    · refine (hby i hi (fun _ hx ↦ nomatch hx) ?_).trans ?_
      · have := hcp.1
        omega
      · have hin : InRegions gv (x.q + BitVec.ofNat 64 i) := by
          rw [hgv]
          refine inRegions_append.mpr (.inl (inRegions_append.mpr (.inr ⟨_, mem_bufB (by omega), inRange_base ?_⟩)))
          show i < 40 * x.c
          omega
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hH.block_byte hin).1
        rw [hv]
        rfl
    · refine hrs _ (inRegions_append.mpr (.inr (inRegions_append.mpr (.inr ⟨_, mem_bufB ?_, inRange_base ?_⟩))))
        inRegions_nil
      · have := hh2.1
        omega
      · have := hh2.1
        show i < 24 * x.cap
        omega
  -- after the growth, with the new buffer
  obtain ⟨-, σ2, H2⟩ := hB.p
  obtain ⟨⟨pl', k1, k2, k3, k4, k5⟩, k6, k7, k8, -⟩ := H2.box _ fun _ _ _ ↦ rfl
  have hpos : 0 < (g' 33).toNat := by omega
  obtain ⟨-, -, hne, -, -, -⟩ := H2.apart.2.2 _ (H2.block (b := (g' 34, 40 * (g' 33).toNat)) List.mem_cons_self)
  let x' : Bufs := { x with q := g' 34, c := (g' 33).toNat }
  have hone : bufB x'.q 40 x'.c = [(g' 34, 40 * (g' 33).toNat)] := ite_eq_right (Nat.pos_iff_ne_zero.mp hpos)
  have hperm' : ((g' 34, 40 * (g' 33).toNat) :: (h1 ++ (h2 ++ bufB x.p 24 x.cap))).Perm (h1 ++ h2 ++ x'.blocks) := by
    rw [Bufs.blocks, hone]
    simp only [List.append_assoc]
    refine .trans ?_ (.append_left h1 (List.perm_middle.symm))
    exact List.perm_middle.symm
  refine At2.walk hp hB (cuts := [19]) (jt := J) w96 ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  refine tail_step (x := x') hp X C hS hSf hoff hfree (by show _ ≤ (g' 33).toNat; omega) hok (AtO.edge (B := c19)
    (σs := σ96) (bl' := fun _ ↦ h1 ++ h2 ++ x'.blocks) (P' := StartP y x' bs css h1 h2 30 31) C hB hm3 hpc3 ok96 ck96
      fun σ' H ↦ ?_)
  refine H.move hperm'.symm opIn_nil fun d hd ↦ ?_
  obtain ⟨-, -, -, -, D⟩ := H.box d fun a ha hn ↦ hd a ((inRegions_perm hperm').mp ha) hn
  refine ⟨⟨pl', k1, k2, k3, k4, k5, ?_, rfl⟩, hn, hh2, ⟨?_, ?_, hne, k8⟩, k7, D⟩
  · show g' 33 = BitVec.ofNat 64 (g' 33).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · show _ ≤ (g' 33).toNat
    omega
  · show (g' 33).toNat < _
    have k7' : (g' 33).toNat ≤ 1024 := k7
    omega

/-- **`extend_trusted` meets its contract.** -/
theorem extTo (hp : Placed code k) (hoff : OffTo Stp rt Sh 2) (hfree : FreeSpec rt Sf) (hres : ResCapTo Stp rt Sr 40)
    (hSh : Sh + 208 ≤ S) (hSf : Sf + 208 ≤ S) (hSr : Sr + 208 ≤ S) : ExtTo Stp rt S := by
  intro t ka ro bs css hv hi y σ m ⟨h, hal, ht, hcss, hlen, hV, hI, u4, u5, u6, u7, w1, w2, w3, w4, hro, himg⟩
  rw [show Kraken.label! extLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨c, q, hc, ⟨v0, v1, v2⟩, hh1, h1, rfl, D1⟩ := hV
  obtain ⟨cap, p, u0, u1, u2, u3, hh2, h2, rfl, D2⟩ := hI
  have hwl : ∀ b ∈ [(reg m .rdi, 24), (reg m .rsi, 64)], b ∈ objAt m [(.rdi, 24), (.rsi, 64)] := fun _ h ↦ h
  obtain ⟨r0, C⟩ := h.pm (F := 208) (wl := [(reg m .rdi, 24), (reg m .rsi, 64)]) (by omega) hwl
  have hob : ObjOk (pm rt S σ m _ r0) [(.rdi, 24), (.rsi, 64)] [1, 2] := h.obj fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, _, rfl, rfl, List.mem_cons_self⟩
    · exact ⟨1, _, rfl, rfl, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
  have X : Ctx S σ m _ t ka ro y := ⟨ht, hro, ⟨w1, w2, w3, w4⟩, himg⟩
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  let x : Bufs := ⟨q, c, p, cap, css.length⟩
  have W : Words y x bs.length m := ⟨by rw [hz]; exact u0, u1, u2, u3, u4, u5, u6, u7, by rw [hz]; exact v0, v1, v2⟩
  obtain ⟨g, hA⟩ := start_step (k := k) (x := x) (h1 := h1) (h2 := h2) X C hob hal W rfl rfl hh2 hh1 hc ⟨D1, D2⟩
  exact run_step hp X C hob hSh hSf hSr hoff hfree hres hlen rfl (fun cs hcs ↦ tuple_ok ht hcss hcs) hA

end

#guard_axioms extTo

end ProverAsm.Bus.X64.LayoutOf.Tail.Extend
