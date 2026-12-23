module

public import ProverAsm.Bus.X64.Fams.Entry
public import Elf.X64.Sym.WalkCmd
public import NativeRustcProverX64.Transcript.Proof.Common
public import ProverAsm.Bus.X64.FoldWindow.Facts
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: the prologue

The walk from the entry to `f` (`entry_step`): the local area and its return slot, new at the edge,
below the frame; the environment's first five objects (the pairs' and rows' words, the identity's
runs' and the rows' `Vec`s, the challenge), new read-only regions at the pointers the environment
holds, and the `SplitEq`'s `loBits` word.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

@[expose] public section

sym_walk wE := run code jumpTargets cuts entry.i entry.S

/-- The edge to `f`: the local area's base, the return slot's, the environment's objects. -/
def σF : List (Nat × Sym) :=
  [(22, .ptr 0 (-3784)), (23, .ptr 0 (-3792))] ++ (List.range 7).map (fun k => (24 + k, .load 2 (8 * k) 8)) ++
    [(31, loBitsAt)]


/-- The heap part of every cut: the regions the task writes. -/
def Hw (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index : Nat) (m0 : MachineData) :
    (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ => InRegions (outs pairs rows identity values r identityPairs eq dst index m0)

/-- The environment's word `j` at the entry: its object's address. -/
def objA (m0 : MachineData) (j : Nat) : BitVec 64 := word m0.dmem (off (reg m0 .rsi) (8 * j))

/-- The label regions, address and size: `memcpy`'s GOT slot, the table, the identity row, `ONE`. -/
def labRs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(gotAddr "memcpy", 8), ((Kraken.label! ".LCPI402_0").toBitVec, 32), ((Kraken.label! onesL).toBitVec, 96),
    ((Kraken.label! oneL).toBitVec, 24)]

/-- The memory the task may change: the stack below RSP and the regions it writes. -/
def Wr (S : Nat) (outs : List (BitVec 64 × Nat)) (m0 : MachineData) (a : BitVec 64) : Prop :=
  scratch m0 S a ∨ InRegions outs a

/-- What every cut from `f` on carries: the direction flag clear; memory as at the entry outside
`Wr`; the local area 3784 bytes below the frame, the return slot 8 below it; the label regions'
bases (ghosts 18 to 21); the environment's objects' (24 to 30) and `loBits`' (31). -/
structure Bs [Kraken.Labels] (S : Nat) (outs : List (BitVec 64 × Nat)) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  mem : SameOutside m0.dmem d.dmem (Wr S outs m0)
  g22 : g 22 = g 17 - BitVec.ofNat 64 3784
  g23 : g 23 = g 22 - BitVec.ofNat 64 8
  lab : ∀ j < 4, g (18 + j) = (labRs.getD j (0, 0)).1
  obj : ∀ j < 7, g (24 + j) = objA m0 j
  lb : g 31 = off (objA m0 6) 72

section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

omit [Host] in
theorem bytesAt_mapped {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi => by rw [h i hi]; rfl

/-- An environment object: data memory, not wrapping, within the bytes the task reads, the word
`8 j` of the environment pointing to it. -/
def EnvObj (inp : BitVec 64 → Prop) (d : DataMem) (env : BitVec 64) (j : Nat) (a : BitVec 64) (n : Nat) :
    Prop :=
  PtrAt d (off env (8 * j)) a ∧ Mapped d a n ∧ NoWrap a n ∧ Within inp a n

/-- The environment's first seven objects, the `SplitEq`'s two `Vec`s as one, and its `loBits`. -/
theorem env_objs (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    ∃ a b c v x ip e : BitVec 64, EnvObj inp m0.dmem (reg m0 .rsi) 0 a 8 ∧
      EnvObj inp m0.dmem (reg m0 .rsi) 1 b 8 ∧ EnvObj inp m0.dmem (reg m0 .rsi) 2 c 24 ∧
      EnvObj inp m0.dmem (reg m0 .rsi) 3 v 24 ∧ EnvObj inp m0.dmem (reg m0 .rsi) 4 x 24 ∧
      EnvObj inp m0.dmem (reg m0 .rsi) 5 ip 24 ∧ EnvObj inp m0.dmem (reg m0 .rsi) 6 e 48 ∧
      Mapped m0.dmem (off e 72) 8 ∧ NoWrap (off e 72) 8 ∧ Within inp (off e 72) 8 ∧ e.toNat + 80 ≤ 2 ^ 64 := by
  obtain ⟨a, b, c, v, x, ip, e, o, h0, h1, h2, h3, h4, h5, h6, -, ha, hb, ⟨pc, hc, -, hcw, -⟩,
    ⟨pv, hv, hvw, -⟩, hx, ⟨pi, hi, -, hiw, -⟩, ⟨⟨⟨lp, hlo⟩, ⟨hp, hhi⟩, hlb⟩, hew, -⟩, -, -, hna, hnb, hnc,
    hnv, hnx, hni, hne, -, -, hwa, hwb, hwx, -⟩ := env_m0 hpre
  unfold NoWrap at hne
  refine ⟨a, b, c, v, x, ip, e, ⟨by simpa [off] using h0, UsizeAt.mapped ha, hna, hwa⟩,
    ⟨h1, UsizeAt.mapped hb, hnb, hwb⟩,
    ⟨h2, VecAt.mapped hc, hnc, hcw⟩, ⟨h3, VecAt.mapped hv.1, hnv, hvw⟩, ?_, ⟨h5, VecAt.mapped hi, hni, hiw⟩,
    ⟨h6, Mapped.append (n := 24) (VecAt.mapped hlo.1) (VecAt.mapped hhi.1), by unfold NoWrap; omega,
      fun i hi => hew i (by omega)⟩, UsizeAt.mapped hlb,
    by unfold NoWrap off; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi => by have := hew (72 + i) (by omega); rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add], by omega⟩
  exact ⟨h4, fun i hi => by
      have hl : r.toBytes.length = 24 := by simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
      exact bytesAt_mapped hx i (by omega), hnx, hwx⟩

/-- An environment object's ghost: the word the environment holds. -/
theorem obj_ghost {env : Env} (hb : env.base 2 = reg m0 .rsi) (h0 : env.mem0 = m0.dmem) {j : Nat}
    {a : BitVec 64} {n : Nat} (h : EnvObj inp m0.dmem (reg m0 .rsi) j a n) :
    (Sym.load 2 (8 * j) 8).eval env = a := by
  show env.load 2 (8 * j) 8 = a
  have hw := h.1.2
  rw [← h0, ← hb] at hw
  rw [NativeRustcProverX64.Transcript.load_word hw]
  simp

/-- A range below the frame and a range apart from the stack are apart. -/
theorem apart_below (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    {b c : BitVec 64} {n m : Nat} (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8)
    (hc : Apart c m (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) : Apart b n c m := by
  have := TaskPre.rsp_sub_toNat hpre.1 (le_refl S)
  unfold Apart at hc ⊢
  rw [this] at hc
  omega

/-- **From the entry to `f`.** -/
theorem entry_step (hp : Placed code k)
    (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0)
        f (Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0) g st)
        ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) (H := Hw pairs rows identity values r identityPairs eq dst index m0) hpre
    (by omega)
  have hsf := TaskPre.stack hpre.1
  have hS0 := TaskPre.rsp_sub_toNat hpre.1 (le_refl S)
  have h48 := TaskPre.rsp_sub_toNat hpre.1 (n := 48) (by omega)
  obtain ⟨oa, ob, oc, ov, ox, oi, oe, ha, hb, hc, hv, hx, hi, he, hlm, hln, hlw, hle⟩ := env_objs hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wE ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entry.envAt k (g0 m0) m0
  have hr := entry_regions (k := k) (m0 := m0) (d := m0)
  have hb0 : env.base 0 = g0 m0 17 := by
    rw [Env.base_eq (n := 56) (by show (entry.envAt k (g0 m0) m0).regions[0]? = _; rw [hr]; rfl), g0_17]
  have hb2 : env.base 2 = reg m0 .rsi := Env.base_eq (n := 64)
    (by show (entry.envAt k (g0 m0) m0).regions[2]? = _; rw [hr]; rfl)
  have e17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := g0_17
  have glow : ∀ j < 22, gOf σF env j = g0 m0 j := fun j hj => by
    interval_cases j <;> rfl
  have g22 : gOf σF env 22 = g0 m0 17 - BitVec.ofNat 64 3784 := by
    show env.base 0 + BitVec.ofInt 64 (-3784) = _
    rw [hb0, show BitVec.ofInt 64 (-3784) = -BitVec.ofNat 64 3784 by decide, ← BitVec.sub_eq_add_neg]
  have t22 : (gOf σF env 22).toNat = (rspOf m0).toNat - 3832 := by
    rw [g22, e17, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [h48]; omega), h48]; omega
  have g23 : gOf σF env 23 = gOf σF env 22 - BitVec.ofNat 64 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [t22]; omega), t22]
    show (env.base 0 + BitVec.ofInt 64 (-3792)).toNat = _
    rw [hb0, e17, show BitVec.ofInt 64 (-3792) = -BitVec.ofNat 64 3792 by decide, ← BitVec.sub_eq_add_neg,
      ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [h48]; omega), h48]
    omega
  have t23 : (gOf σF env 23).toNat = (rspOf m0).toNat - 3840 := by
    rw [g23, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [t22]; omega), t22]; omega
  obtain ⟨l22, e22⟩ : ∃ l, gOf σF env 22 = l := ⟨_, rfl⟩
  obtain ⟨l23, e23⟩ : ∃ l, gOf σF env 23 = l := ⟨_, rfl⟩
  rw [e22] at t22
  rw [e23] at t23
  have gobj : ∀ {j : Nat} {a : BitVec 64} {n : Nat}, j < 7 → EnvObj inp m0.dmem (reg m0 .rsi) j a n →
      gOf σF env (24 + j) = a := fun {j a n} hj h => by
    have := obj_ghost (env := env) hb2 rfl h
    interval_cases j <;> exact this
  have glb : gOf σF env 31 = off oe 72 := by
    show (Sym.load 2 (8 * 6) 8).eval env + BitVec.ofNat 64 72 = _
    rw [obj_ghost (env := env) hb2 rfl he]
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- every region of `f`: on the stack (the frame, the local area, the return slot), or apart from it
  have hres := res_facts hpre
  have hro := fun b n hx => ro_facts (m0 := m0) hpre (by omega) (b := b) (n := n) hx
  have objOk : ∀ {a : BitVec 64} {n : Nat}, 0 < n → Mapped m0.dmem a n ∧ NoWrap a n ∧ Within inp a n →
      Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧ Apart a n (reg m0 .rdi) 96 ∧
        ∀ i < n, ¬Out S m0 (a + BitVec.ofNat 64 i) := fun hn h => by
    obtain ⟨h1, h2, h3⟩ := TaskPre.within_off hpre.1 (by omega) h.2.2 h.2.1 hn
    exact ⟨h1, h2 _ (List.mem_cons_self ..) hres.1 (show 0 < 96 by decide), h3⟩
  have hreg : ∀ g : Nat → BitVec 64, f.regions g =
      [(g 17, 56), (g 5, 96), (g 4, 64), (g 18, 8), (g 19, 32), (g 20, 96), (g 21, 24), (g 22, 3784),
        (g 23, 8), (g 24, 8), (g 25, 8), (g 26, 24), (g 27, 24), (g 28, 24), (g 29, 24), (g 30, 48),
        (g 31, 8)] := fun _ => rfl
  have l5 : gOf σF env 5 = reg m0 .rdi := by rw [glow 5 (by omega)]; exact g0_reg .rdi
  have l4 : gOf σF env 4 = reg m0 .rsi := by rw [glow 4 (by omega)]; exact g0_reg .rsi
  have l17 : gOf σF env 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [glow 17 (by omega)]; exact e17
  have l18 : gOf σF env (18 + 0) = gotAddr "memcpy" := by rw [glow _ (by omega)]; exact g0_lab (by decide)
  have l19 : gOf σF env (18 + 1) = (Kraken.label! ".LCPI402_0").toBitVec := by
    rw [glow _ (by omega)]; exact g0_lab (by decide)
  have l20 : gOf σF env (18 + 2) = (Kraken.label! onesL).toBitVec := by
    rw [glow _ (by omega)]; exact g0_lab (by decide)
  have l21 : gOf σF env (18 + 3) = (Kraken.label! oneL).toBitVec := by
    rw [glow _ (by omega)]; exact g0_lab (by decide)
  have hregs : f.regions (gOf σF env) =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 96), (reg m0 .rsi, 64), (gotAddr "memcpy", 8),
        ((Kraken.label! ".LCPI402_0").toBitVec, 32), ((Kraken.label! onesL).toBitVec, 96),
        ((Kraken.label! oneL).toBitVec, 24), (l22, 3784), (l23, 8), (oa, 8), (ob, 8),
        (oc, 24), (ov, 24), (ox, 24), (oi, 24), (oe, 48), (off oe 72, 8)] := by
    rw [hreg, l17, l5, l4, ← l18, ← l19, ← l20, ← l21, e22, e23, gobj (j := 0) (by decide) ha,
      gobj (j := 1) (by decide) hb, gobj (j := 2) (by decide) hc, gobj (j := 3) (by decide) hv,
      gobj (j := 4) (by decide) hx, gobj (j := 5) (by decide) hi, gobj (j := 6) (by decide) he, glb]
  -- the stack's regions, and the others apart from the stack
  have cls : ∀ r2 b2 n2, (f.regions (gOf σF env))[r2]? = some (b2, n2) →
      ((rspOf m0).toNat - S ≤ b2.toNat ∧ b2.toNat + n2 ≤ (rspOf m0).toNat + 8 ∧ (r2 = 0 ∨ r2 = 7 ∨ r2 = 8)) ∨
        (Apart b2 n2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧ (r2 = 1 ∨ r2 ∈ f.ro)) := fun r2 b2 n2 h => by
    rw [hregs] at h
    have rov : ∀ {b n}, (b, n) ∈ roRegs m0 → Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
      fun {b n} hx => by
        simp only [roRegs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (TaskPre.within_off hpre.1 (by omega) (envblk_facts hpre).2.2 (envblk_facts hpre).1
            (by decide)).1
        · exact (got_facts hpre).2.2.1
        · exact (const_facts hpre (t := (".LCPI402_0", reduceNibbles ++ reduceNibbles)) (by simp [consts])).2.2.2.1
        · exact (const_facts hpre (t := (onesL, wordsLE [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0])) (by simp [consts])).2.2.2.1
        · exact (const_facts hpre (t := (oneL, wordsLE [1, 0, 0])) (by simp [consts])).2.2.2.1
    match r2, h with
    | 0, h => cases h; exact .inl ⟨by rw [h48]; omega, by rw [h48]; omega, .inl rfl⟩
    | 1, h => cases h; exact .inr ⟨hres.2.2, .inl rfl⟩
    | 2, h => cases h; exact .inr ⟨rov (by simp [roRegs]), .inr (by decide)⟩
    | 3, h => cases h; exact .inr ⟨rov (by simp [roRegs]), .inr (by decide)⟩
    | 4, h => cases h; exact .inr ⟨rov (by simp [roRegs]), .inr (by decide)⟩
    | 5, h => cases h; exact .inr ⟨rov (by simp [roRegs]), .inr (by decide)⟩
    | 6, h => cases h; exact .inr ⟨rov (by simp [roRegs]), .inr (by decide)⟩
    | 7, h => cases h; exact .inl ⟨by rw [t22]; omega, by rw [t22]; omega, .inr (.inl rfl)⟩
    | 8, h => cases h; exact .inl ⟨by rw [t23]; omega, by rw [t23]; omega, .inr (.inr rfl)⟩
    | 9, h => cases h; exact .inr ⟨(objOk (by decide) ha.2).1, .inr (by decide)⟩
    | 10, h => cases h; exact .inr ⟨(objOk (by decide) hb.2).1, .inr (by decide)⟩
    | 11, h => cases h; exact .inr ⟨(objOk (by decide) hc.2).1, .inr (by decide)⟩
    | 12, h => cases h; exact .inr ⟨(objOk (by decide) hv.2).1, .inr (by decide)⟩
    | 13, h => cases h; exact .inr ⟨(objOk (by decide) hx.2).1, .inr (by decide)⟩
    | 14, h => cases h; exact .inr ⟨(objOk (by decide) hi.2).1, .inr (by decide)⟩
    | 15, h => cases h; exact .inr ⟨(objOk (by decide) he.2).1, .inr (by decide)⟩
    | 16, h => cases h; exact .inr ⟨(objOk (by decide) ⟨hlm, hln, hlw⟩).1, .inr (by decide)⟩
  have frame1 := (frame_facts hpre (by omega)).2.2.2
  have hsame : SameOutside m0.dmem st'.data.dmem (InLim env [(0, 0, 48)]) :=
    hm.sameOutside_within hA.wf (by decide +kernel)
  have hmem : SameOutside m0.dmem st'.data.dmem
      (Wr S (outs pairs rows identity values r identityPairs eq dst index m0) m0) :=
    hsame.mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_singleton] at hq
      subst hq
      have hb' : (entry.envAt k (g0 m0) m0).regions[0]? = some (b, sz) := hb
      rw [hr] at hb'
      cases hb'
      dsimp only at h1 h2
      refine .inl ?_
      unfold scratch
      rw [inRange_iff (by rw [hS0]; omega), hS0]
      rw [h48] at h1 h2
      omega
  refine .done _ ⟨_, hA.next (B := f) hm hpc (σ := σF) (p := 7) (lim := [(0, 0, 48)])
    (by decide +kernel) ?_ ?_ ?_ ?_ ⟨(hm.df).trans hpre.1.1, hmem, by rw [g22, glow 17 (by omega)], g23,
      fun j hj => ?_, fun j hj => ?_, ?_⟩⟩
  · -- the new regions
    intro r hr b n hbn
    have hbn' := hbn
    rw [hregs] at hbn'
    -- a stack range is apart from the stack's others and from every range apart from the stack
    have stk : ∀ {r b n}, (rspOf m0).toNat - S ≤ b.toNat → b.toNat + n ≤ (rspOf m0).toNat - 48 →
        ∀ r2 b2 n2, r2 ≠ r → (f.regions (gOf σF env))[r2]? = some (b2, n2) →
        (r2 = 0 ∨ r2 = 7 ∨ r2 = 8 → Apart b n b2 n2) → Apart b n b2 n2 := fun h1 h2 r2 b2 n2 _ h2' hs => by
      rcases cls r2 b2 n2 h2' with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact hs h
      · exact apart_below hpre h1 (by omega) h
    have obj : ∀ {r a n}, 0 < n → Mapped m0.dmem a n ∧ NoWrap a n ∧ Within inp a n → r ∈ f.ro →
        Mapped st'.data.dmem a n ∧ NoWrap a n ∧
        (∀ r2 b2 n2, r2 ≠ r → (f.regions (gOf σF env))[r2]? = some (b2, n2) → (r ∉ f.ro ∨ r2 ∉ f.ro) →
          Apart a n b2 n2) ∧ (r ∉ f.born → ∀ i < n, ¬Out S m0 (a + BitVec.ofNat 64 i)) ∧
        (r ∈ f.born → ∀ i < n, Out S m0 (a + BitVec.ofNat 64 i) ∨ m0.dmem.get? (a + BitVec.ofNat 64 i) = none) :=
      fun {r a n} hn h hrro => by
        obtain ⟨hs, hr1, hout⟩ := objOk hn h
        refine ⟨fun i hi => hk _ (h.1 i hi), h.2.1, fun r2 b2 n2 _ h2 hor => ?_, fun _ => hout,
          fun hb => absurd hb (by
            have e1 : f.ro = [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16] := rfl
            have e2 : f.born = [7, 8] := rfl
            rw [e1] at hrro; rw [e2]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrro ⊢; omega)⟩
        have hr2 : r2 ∉ f.ro := hor.resolve_left (not_not.mpr hrro)
        rcases cls r2 b2 n2 h2 with ⟨h1, h2', -⟩ | ⟨-, h1 | h1⟩
        · have := apart_below hpre h1 h2' hs
          unfold Apart at this ⊢; omega
        · subst h1; rw [hregs] at h2; cases h2; exact hr1
        · exact absurd h1 hr2
    have stkFresh : ∀ {r b n}, (rspOf m0).toNat - S ≤ b.toNat → b.toNat + n ≤ (rspOf m0).toNat - 48 →
        r ∈ f.born → (∀ r2 b2 n2, r2 ≠ r → (f.regions (gOf σF env))[r2]? = some (b2, n2) →
          (r2 = 0 ∨ r2 = 7 ∨ r2 = 8 → Apart b n b2 n2)) →
        Mapped st'.data.dmem b n ∧ NoWrap b n ∧
        (∀ r2 b2 n2, r2 ≠ r → (f.regions (gOf σF env))[r2]? = some (b2, n2) → (r ∉ f.ro ∨ r2 ∉ f.ro) →
          Apart b n b2 n2) ∧ (r ∉ f.born → ∀ i < n, ¬Out S m0 (b + BitVec.ofNat 64 i)) ∧
        (r ∈ f.born → ∀ i < n, Out S m0 (b + BitVec.ofNat 64 i) ∨ m0.dmem.get? (b + BitVec.ofNat 64 i) = none) :=
      fun {r b n} h1 h2 hrb hs => by
        obtain ⟨hmap, hnw, hout, -, -⟩ := TaskPre.stack_part hpre.1 (by omega) hk h1 h2
        exact ⟨hmap, hnw, fun r2 b2 n2 hne h2' _ => stk h1 h2 r2 b2 n2 hne h2' (hs r2 b2 n2 hne h2'),
          fun h => absurd hrb h, fun _ i hi => .inl (hout i hi)⟩
    match r, hr, hbn' with
    | 0, hr, _ | 1, hr, _ | 2, hr, _ | 3, hr, _ | 4, hr, _ | 5, hr, _ | 6, hr, _ => exact absurd hr (by decide)
    | r + 17, _, hbn' => rw [List.getElem?_eq_none (by simp)] at hbn'; cases hbn'
    | 7, _, hbn' =>
      cases hbn'
      refine stkFresh (by rw [t22]; omega) (by rw [t22]; omega) (by decide) fun r2 b2 n2 hne h2 hs => ?_
      rw [hregs] at h2
      unfold Apart
      rcases hs with rfl | rfl | rfl
      · cases h2; rw [t22, h48]; omega
      · exact absurd rfl hne
      · cases h2; rw [t22, t23]; omega
    | 8, _, hbn' =>
      cases hbn'
      refine stkFresh (by rw [t23]; omega) (by rw [t23]; omega) (by decide) fun r2 b2 n2 hne h2 hs => ?_
      rw [hregs] at h2
      unfold Apart
      rcases hs with rfl | rfl | rfl
      · cases h2; rw [t23, h48]; omega
      · cases h2; rw [t22, t23]; omega
      · exact absurd rfl hne
    | 9, _, hbn' => cases hbn'; exact obj (by decide) ha.2 (by decide)
    | 10, _, hbn' => cases hbn'; exact obj (by decide) hb.2 (by decide)
    | 11, _, hbn' => cases hbn'; exact obj (by decide) hc.2 (by decide)
    | 12, _, hbn' => cases hbn'; exact obj (by decide) hv.2 (by decide)
    | 13, _, hbn' => cases hbn'; exact obj (by decide) hx.2 (by decide)
    | 14, _, hbn' => cases hbn'; exact obj (by decide) hi.2 (by decide)
    | 15, _, hbn' => cases hbn'; exact obj (by decide) he.2 (by decide)
    | 16, _, hbn' => cases hbn'; exact obj (by decide) ⟨hlm, hln, hlw⟩ (by decide)
  · -- the aliases: the return slot's, the environment's objects' (its words as at the entry)
    have hblk := ro_facts hpre (by omega) (b := reg m0 .rsi) (n := 64) (by simp [roRegs])
    have hbyte : ∀ i < 64, st'.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) =
        m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) := fun i hi => hsame _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_singleton] at hq
      subst hq
      have hb' : (entry.envAt k (g0 m0) m0).regions[0]? = some (b, sz) := hb
      rw [hr] at hb'
      cases hb'
      have hap := hblk.2.2.1
      have hnw := hblk.1
      unfold Apart at hap
      unfold NoWrap at hnw
      dsimp only at h1 h2
      rw [toNat_add_ofNat _ _ (by omega), h48] at h1 h2
      rw [h48] at hap
      omega
    have hload : ∀ o, o + 8 ≤ 64 → (f.envAt k (gOf σF env) st'.data).load 2 o 8 = env.load 2 o 8 :=
      fun o ho => by
        unfold Env.load
        have e1 : (f.envAt k (gOf σF env) st'.data).base 2 = reg m0 .rsi := l4
        rw [e1, hb2]
        refine congrArg _ (congrArg _ (List.map_congr_left fun i hi => ?_))
        rw [List.mem_range] at hi
        show (st'.data.dmem.get? _).getD 0 = (m0.dmem.get? _).getD 0
        rw [hbyte _ (by omega)]
    intro q hq
    change q ∈ (Sym.ptr 7 (-8), 8, (0 : Int)) :: (envAl ++ []) at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · show gOf σF env 22 + BitVec.ofInt 64 (-8) = gOf σF env 23 + BitVec.ofInt 64 0
      rw [g23, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, BitVec.sub_eq_add_neg,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rw [List.append_nil, envAl, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    swap
    · show (f.envAt k (gOf σF env) st'.data).load 2 48 8 + BitVec.ofNat 64 72 =
        gOf σF env 31 + BitVec.ofInt 64 0
      rw [hload _ (by omega), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hj
    show (f.envAt k (gOf σF env) st'.data).load 2 (8 * j) 8 =
      (f.envAt k (gOf σF env) st'.data).base (9 + j) + BitVec.ofInt 64 0
    rw [hload _ (by omega), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    interval_cases j <;> rfl
  · -- alignment
    have htal := (const_facts hpre (t := (".LCPI402_0", reduceNibbles ++ reduceNibbles))
      (by simp [consts])).2.2.2.2.2
    have htal' : (Kraken.label! ".LCPI402_0").toBitVec.toNat % 32 = 0 := by
      simpa [tableAlign] using htal
    have hal : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (f.envAt k (gOf σF env) st'.data).base r = b →
        b.toNat % 2 ^ n = 0 → n ≤ 6 →
        ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval (f.envAt k (gOf σF env) st'.data)).toNat < 1 :=
      fun r b n hb hbn hn => by
        show (BinOp.apply .and .W64 ((f.envAt k (gOf σF env) st'.data).base r + BitVec.ofInt 64 0)
          (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
        rw [hb]
        simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
          Nat.and_two_pow_sub_one_eq_mod]
        omega
    have b7 : (f.envAt k (gOf σF env) st'.data).base 7 = l22 := by rw [← e22]; rfl
    have b4 : (f.envAt k (gOf σF env) st'.data).base 4 = (Kraken.label! ".LCPI402_0").toBitVec := l19
    have h16 : (rspOf m0).toNat % 16 = 8 := hpre.1.2.2.1
    intro q hq
    simp only [f, mk, alignB, alignFact, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hal 7 _ 4 b7 (by rw [t22]; omega) (by omega)
    · exact hal 4 _ 5 b4 htal' (by omega)
    · exact hal 4 _ 4 b4 (by omega) (by omega)
  · -- the frame's writes
    intro a h
    rcases h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
    · exact .inr h
  · -- the label regions' bases
    match j, hj with
    | 0, _ => exact l18
    | 1, _ => exact l19
    | 2, _ => exact l20
    | 3, _ => exact l21
  · -- the environment's objects
    have hw : ∀ {j a n}, EnvObj inp m0.dmem (reg m0 .rsi) j a n → objA m0 j = a := fun h =>
      FoldWindow.ptr_word h.1
    match j, hj with
    | 0, _ => rw [gobj (j := 0) (by decide) ha, hw ha]
    | 1, _ => rw [gobj (j := 1) (by decide) hb, hw hb]
    | 2, _ => rw [gobj (j := 2) (by decide) hc, hw hc]
    | 3, _ => rw [gobj (j := 3) (by decide) hv, hw hv]
    | 4, _ => rw [gobj (j := 4) (by decide) hx, hw hx]
    | 5, _ => rw [gobj (j := 5) (by decide) hi, hw hi]
    | 6, _ => rw [gobj (j := 6) (by decide) he, hw he]
  · -- `loBits`
    rw [glb, show objA m0 6 = oe from FoldWindow.ptr_word he.1]

end

end

end ProverAsm.Bus.X64.Fams
