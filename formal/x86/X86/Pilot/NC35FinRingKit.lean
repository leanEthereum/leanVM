module

public import X86.Pilot.NC35FinKit
public import X86.Pilot.Memcpy
public import X86.Pilot.Memset

/-!
# `Terms::project`'s pool task (`New_call_35`): the rings' kit

What a rings step writes, as one predicate (`InWin`): a byte of the stack below the frame, or in a window of the frame
(offsets from `G m`). Through such a change: `FB` (`fb_win`), the row (`row_win`), a frame table (`ws_win`), a frame
word (`fwd_win`). A walk's writes (`walk_win`) and the callees' (`call_win`, `out_win`) as windows; the callees'
preconditions over frame buffers (`mc_pre`, `ms_pre`).
-/

namespace X86.Pilot.NC35FinRingKit

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit

@[expose] public section

variable [AllocModel]

/-- A byte a step may write: in the stack below the frame, or in a window of `lim` (offsets from `G m`). -/
def InWin (m : MachineData) (lim : List (Nat × Nat)) (q : BitVec 64) : Prop :=
  (Z m).toNat ≤ q.toNat ∧ ((∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2 ∧
    w.2 ≤ 5888) ∨ q.toNat < (G m).toNat)

theorem win_app {m : MachineData} {l1 l2 : List (Nat × Nat)} {d1 d2 d3 : DataMem}
    (h1 : SameOutside d1 d2 (InWin m l1)) (h2 : SameOutside d2 d3 (InWin m l2)) :
    SameOutside d1 d3 (InWin m (l1 ++ l2)) :=
  (h1.trans h2).mono fun _ h => h.elim
    (fun ⟨a, b⟩ => ⟨a, b.imp (fun ⟨w, hw, c⟩ => ⟨w, List.mem_append_left _ hw, c⟩) id⟩)
    (fun ⟨a, b⟩ => ⟨a, b.imp (fun ⟨w, hw, c⟩ => ⟨w, List.mem_append_right _ hw, c⟩) id⟩)

/-- Windows inside larger ones. -/
theorem win_cover {m : MachineData} {l1 l2 : List (Nat × Nat)} {d d' : DataMem} (h : SameOutside d d' (InWin m l1))
    (hc : ∀ w ∈ l1, ∃ w' ∈ l2, w'.1 ≤ w.1 ∧ w.2 ≤ w'.2 ∧ w'.2 ≤ 5888) :
    SameOutside d d' (InWin m l2) :=
  h.mono fun _ ⟨a, h⟩ => ⟨a, h.imp (fun ⟨w, hw, x, y, _⟩ => by
    obtain ⟨w', hw', c1, c2, c3⟩ := hc w hw
    exact ⟨w', hw', by omega_only [x, c1], by omega_only [y, c2], c3⟩) id⟩

section
variable {m : MachineData} (hpre : Pre m)
include hpre

theorem win_stk {lim : List (Nat × Nat)} {q : BitVec 64} (h : InWin m lim q) :
    (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨w, _, _, b, c⟩ | b
  · omega_only [b, c, g4]
  · omega_only [b, g4]

omit hpre in
theorem win_fr {lim : List (Nat × Nat)} {q : BitVec 64} (h : InWin m lim q) :
    (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨
      (G m).toNat + 5888 ≤ q.toNat := by
  rcases h.2 with ⟨w, hw, a, b, _⟩ | b
  · exact .inl ⟨w, hw, a, b⟩
  · exact .inr (.inl b)

variable [XHostV]

/-- **`FB` through a step's writes.** -/
theorem fb_win {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {st st' : MachineState}
    (hF : FB m t d0 A rc rp st) {lim : List (Nat × Nat)} (hf : SameOutside st.data.dmem st'.data.dmem (InWin m lim))
    (hok : offOk lim = true) (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df)
    (hsp : rspOf st'.data = G m) (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : FB m t d0 A rc rp st' :=
  fb_stk hpre hf (fun _ h => win_stk hpre h) rfl rfl hF lim (fun _ h => win_fr h) hok hk hdf hsp hbp h15

/-- **The row through a step's writes.** -/
theorem row_win {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {st : MachineState} {d' : DataMem}
    (hF : FB m t d0 A rc rp st) {lim : List (Nat × Nat)} (hf : SameOutside st.data.dmem d' (InWin m lim))
    {row : Nat → BitVec 64} (h : RowAt m st.data.dmem rp row) : RowAt m d' rp row :=
  row_stk hpre hf (fun _ h => win_stk hpre h) hF.bd.k0 hF.rcap hF.rb h

end

/-- A frame table through a step's writes its offsets miss (decided). -/
theorem ws_win {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (InWin m lim)) {tbl : List (Nat × BitVec 64)} (h : WordsAt d (G m) tbl) (os : List Nat)
    (hos : tbl.map Prod.fst = os) (hd : avoid os lim = true) : WordsAt d' (G m) tbl :=
  ws_keep hpre h hf lim (fun _ h => win_fr h) os hos hd

/-- A frame word through a step's writes it misses (decided). -/
theorem fwd_win {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (InWin m lim)) (o : Nat) (hd : avoid [o] lim = true) : fwd m d' o = fwd m d o :=
  ws_win hpre hf (tbl := [(o, fwd m d o)]) (fun _ hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl) [o] rfl hd _ (.head _)

/-- A frame word through a step's writes it misses. -/
theorem fwd_winP {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (InWin m lim)) {o : Nat} (ho : o + 8 ≤ 5888)
    (hav : ∀ w ∈ lim, o + 8 ≤ w.1 ∨ w.2 ≤ o) : fwd m d' o = fwd m d o := by
  unfold fwd
  refine hf.word fun i hi h => ?_
  have e : (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (G m).toNat + (o + i) := by
    rw [add_off, g_add hpre (by omega_only [ho, hi])]
  rcases h with ⟨_, ⟨w, hw, a, b, _⟩ | b⟩
  · rw [e] at a b
    rcases hav w hw with c | c
    · omega_only [a, c, hi]
    · omega_only [b, c]
  · rw [e] at b; omega_only [b]

/-- A walk's writes in the frame's region (`F m`, 5920 bytes) as windows from `G m`. -/
theorem walk_win {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (fun q => ∃ p ∈ lim, (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2))
    (hl : lim.all (fun p => decide (p.2.2 ≤ 5920)) = true) :
    SameOutside d d' (InWin m (lim.map fun p => (p.2.1 - 32, p.2.2 - 32))) := by
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  refine hf.mono fun q ⟨p, hp, a, b⟩ => ⟨by omega_only [a, f0, f1], ?_⟩
  have h5 : p.2.2 ≤ 5920 := of_decide_eq_true (List.all_eq_true.mp hl p hp)
  by_cases hq : q.toNat < (G m).toNat
  · exact .inr hq
  · exact .inl ⟨_, List.mem_map_of_mem hp, by omega_only [a, hq, f0, g3], by omega_only [b, hq, f0, g3],
      by omega_only [h5]⟩

section
variable {m : MachineData} (hpre : Pre m)
include hpre

/-- A callee's buffer in the frame and its red zone below RSP `G m - 8` as windows. -/
theorem call_win {o n : Nat} (hon : o + n ≤ 5888) {sp : BitVec 64} (hsp : sp.toNat + 8 = (G m).toNat) :
    ∀ q, (InRange (G m + BitVec.ofNat 64 o) n q ∨ InRange (sp - BitVec.ofNat 64 40) 40 q) →
      InWin m [(o, o + n)] q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have e := g_add hpre (o := o) (by omega_only [hon])
  intro q h
  rcases h with h | h
  · rw [inRange_iff (by omega_only [e, hon, g4, g0, g1, g5]), e] at h
    exact ⟨by omega_only [h, g3], .inl ⟨_, .head _, h.1, by omega_only [h], hon⟩⟩
  · have e2 : (sp - BitVec.ofNat 64 40).toNat = sp.toNat - 40 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega_only [hsp, g3]
    rw [inRange_iff (by omega_only [e2, hsp, g3, g4, g0, g1, g5]), e2] at h
    exact ⟨by omega_only [h, hsp, g3], .inr (by omega_only [h, hsp, g3])⟩

/-- A callee's 128-byte output in the frame as a window. -/
theorem out_win {o : Nat} (hon : o + 128 ≤ 5888) :
    ∀ q, InRange (G m + BitVec.ofNat 64 o) 128 q → InWin m [(o, o + 128)] q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have e := g_add hpre (o := o) (by omega_only [hon])
  intro q h
  rw [inRange_iff (by omega_only [e, hon, g4, g0, g1, g5]), e] at h
  exact ⟨by omega_only [h, g3], .inl ⟨_, .head _, h.1, h.2, hon⟩⟩

/-- Stack bytes, data memory. -/
theorem stk_map {d : DataMem} (hk : Kept m.dmem d) {a : BitVec 64} {n : Nat} (h1 : (Z m).toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ (Z m).toNat + (stack + 8200)) : Mapped d a n ∧ NoWrap a n :=
  part_ok hpre.kMap hpre.kNw hk h1 h2

/-- `memcpy`'s precondition: the destination in the frame, RSP `G m - 8`. -/
theorem mc_pre {st : MachineData} (hk : Kept m.dmem st.dmem) {o n : Nat} (hon : o + n ≤ 5888)
    (hdi : Memcpy.dst st = G m + BitVec.ofNat 64 o) (hdx : Memcpy.len st = n)
    (hsp : (rspOf st).toNat + 8 = (G m).toNat) (hdf : st.df = false)
    (hsM : Mapped st.dmem (Memcpy.src st) n) (hsN : NoWrap (Memcpy.src st) n)
    (hsd : Apart (G m + BitVec.ofNat 64 o) n (Memcpy.src st) n)
    (hsz : Apart (Memcpy.src st) n (rspOf st - BitVec.ofNat 64 40) 48) : Memcpy.Pre st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have e := g_add hpre (o := o) (by omega_only [hon])
  have ez : (Memcpy.zone st).toNat = (rspOf st).toNat - 40 := by
    unfold Memcpy.zone; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega_only [hsp, g3]
  obtain ⟨hdM, hdN⟩ := stk_map hpre hk (a := G m + BitVec.ofNat 64 o) (n := n) (by omega_only [e, g3])
    (by omega_only [e, hon, g4, g0, g1])
  obtain ⟨hzM, hzN⟩ := stk_map hpre hk (a := Memcpy.zone st) (n := 48) (by omega_only [ez, hsp, g3])
    (by omega_only [ez, hsp, g3, g4, g0, g1])
  refine ⟨hdi ▸ hdx ▸ hdM, hdi ▸ hdx ▸ hdN, hdx ▸ hsM, hdx ▸ hsN, hdi ▸ hdx ▸ hsd, hzM, hzN, ?_,
    hdx ▸ hsz, ?_, hdf⟩
  · rw [hdi, hdx]; unfold Apart; rw [e, ez]; omega_only [hsp, g3]
  · have : (G m).toNat % 32 = 0 := g2
    omega_only [this, hsp]

/-- `memcpy`'s source in the frame. -/
theorem mc_src {st : MachineData} (hk : Kept m.dmem st.dmem) {o a n : Nat} (hon : o + n ≤ 5888) (han : a + n ≤ 5888)
    (hs : Memcpy.src st = G m + BitVec.ofNat 64 a) (hap : o + n ≤ a ∨ a + n ≤ o)
    (hsp : (rspOf st).toNat + 8 = (G m).toNat) :
    Mapped st.dmem (Memcpy.src st) n ∧ NoWrap (Memcpy.src st) n ∧
      Apart (G m + BitVec.ofNat 64 o) n (Memcpy.src st) n ∧
      Apart (Memcpy.src st) n (rspOf st - BitVec.ofNat 64 40) 48 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have e := g_add hpre (o := o) (by omega_only [hon])
  have ea := g_add hpre (o := a) (by omega_only [han])
  have ez : (rspOf st - BitVec.ofNat 64 40).toNat = (rspOf st).toNat - 40 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega_only [hsp, g3]
  obtain ⟨hM, hN⟩ := stk_map hpre hk (a := G m + BitVec.ofNat 64 a) (n := n) (by omega_only [ea, g3])
    (by omega_only [ea, han, g4, g0, g1])
  rw [hs]
  refine ⟨hM, hN, ?_, ?_⟩
  · unfold Apart; rw [e, ea]; omega_only [hap]
  · unfold Apart; rw [ea, ez]; omega_only [hsp, g3]

/-- `memset`'s precondition: the destination in the frame, RSP `G m - 8`. -/
theorem ms_pre {st : MachineData} (hk : Kept m.dmem st.dmem) {o n : Nat} (hon : o + n ≤ 5888)
    (hdi : Memset.dst st = G m + BitVec.ofNat 64 o) (hdx : Memset.len st = n)
    (hsp : (rspOf st).toNat + 8 = (G m).toNat) (hdf : st.df = false) : Memset.Pre st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have e := g_add hpre (o := o) (by omega_only [hon])
  have ez : (Memset.zone st).toNat = (rspOf st).toNat - 40 := by
    unfold Memset.zone; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega_only [hsp, g3]
  obtain ⟨hdM, hdN⟩ := stk_map hpre hk (a := G m + BitVec.ofNat 64 o) (n := n) (by omega_only [e, g3])
    (by omega_only [e, hon, g4, g0, g1])
  obtain ⟨hzM, hzN⟩ := stk_map hpre hk (a := Memset.zone st) (n := 48) (by omega_only [ez, hsp, g3])
    (by omega_only [ez, hsp, g3, g4, g0, g1])
  refine ⟨hdi ▸ hdx ▸ hdM, hdi ▸ hdx ▸ hdN, hzM, hzN, ?_, ?_, hdf⟩
  · rw [hdi, hdx]; unfold Apart; rw [e, ez]; omega_only [hsp, g3]
  · have : (G m).toNat % 32 = 0 := g2
    omega_only [this, hsp]

end

/-- `n_terms` as a number. -/
theorem nT_eq [XHostV] {m : MachineData} (hP : BP m) : nT m = clN m + 128 * rgN m := by
  have h : 16 * ((word m.dmem (cw m 24 + BitVec.ofNat 64 16)).toNat +
      128 * (word m.dmem (cw m 24 + BitVec.ofNat 64 64)).toNat) ≤ 9223372036854775800 := hP.nt16
  show (word m.dmem (cw m 24 + BitVec.ofNat 64 16) + word m.dmem (cw m 24 + BitVec.ofNat 64 64) *
    BitVec.ofNat 64 128).toNat = (word m.dmem (cw m 24 + BitVec.ofNat 64 16)).toNat +
    128 * (word m.dmem (cw m 24 + BitVec.ofNat 64 64)).toNat
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow]
  omega_only [h]

/-! ## `transpose_s_hat`'s table -/

omit [AllocModel] in
theorem tT_succ_of {R : Run} {n w : Nat} (h : sbit R n w = false) : tT R (n + 1) w = tT R n w := by
  unfold tT
  simp only [bsum, h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

omit [AllocModel] in
theorem xbit_slice {R : Run} {n w : Nat} (hw : w < 128) : xbit (slice R n 0) (slice R n 1) w = sbit R n w := by
  unfold xbit sbit
  by_cases h : w < 64
  · simp only [h, ↓reduceIte, Nat.div_eq_of_lt h]
  · simp only [h, ↓reduceIte, show w / 64 = 1 by omega_only [h, hw]]

omit [AllocModel] in
theorem tX_self {R : Run} {n w : Nat} (hw : w < 128) : tX R n (slice R n 0) (slice R n 1) w = tT R n w := by
  unfold tX
  rw [xbit_slice hw]
  cases sbit R n w <;> simp

omit [AllocModel] in
/-- A zero slice has no bit. -/
theorem sbit_zero {R : Run} {n : Nat} (h : slice R n 0 ||| slice R n 1 = 0) {w : Nat} (hw : w < 128) :
    sbit R n w = false := by
  obtain ⟨h0, h1⟩ := BitVec.or_eq_zero_iff.mp h
  unfold sbit
  by_cases hl : w < 64
  · rw [Nat.div_eq_of_lt hl, h0]; simp
  · rw [show w / 64 = 1 by omega_only [hl, hw], h1]; simp

omit [AllocModel] in
/-- `SHLX` of 1 by `n < 64`. -/
theorem shl1 : ∀ n < 64, BinOp.apply .shl .W64 1 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n) := by
  decide +kernel

omit [AllocModel] in
/-- `SHL` by 4. -/
theorem shl4 (x : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  have h4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  show x % 2 ^ 64 * 16 % 2 ^ 64 = 16 * x % 2 ^ 64
  omega_only []

/-! ## The frame's environment -/

section
variable {m : MachineData} (hpre : Pre m)
include hpre

theorem envF {d : MachineData} (hk : Kept m.dmem d.dmem) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (Env.ofMachine d [(F m, 5920)] vars ret).WF := by
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  exact Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem matchF [XHostV] {d : MachineData} (hsp : rspOf d = G m) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Match (Env.ofMachine d [(F m, 5920)] vars ret) SF d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hrsp : d.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  match_with using [SF] [hrsp] [hal]

/-- A frame word as the environment's load. -/
theorem ldF {d : MachineData} (hk : Kept m.dmem d.dmem) {vars : Nat → BitVec 64} {ret : BitVec 64} (o : Nat)
    (ho : o + 8 ≤ 5888) : (Env.ofMachine d [(F m, 5920)] vars ret).load 0 (o + 32) 8 = fwd m d.dmem o := by
  obtain ⟨hmF, -⟩ := mapF hpre hk
  unfold fwd
  rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]

/-- A walk's writes as windows. -/
theorem walkW [XHostV] {d d' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d [(F m, 5920)] vars ret) S d') (hwf : (Env.ofMachine d [(F m, 5920)] vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hl0 : lim.all (fun p => p.1 == 0) = true)
    (hl5 : lim.all (fun p => decide (p.2.2 ≤ 5920)) = true) :
    SameOutside d.dmem d'.dmem (InWin m (lim.map fun p => (p.2.1 - 32, p.2.2 - 32))) :=
  walk_win hpre (frR hm hwf hw (r := 0) rfl hl0) hl5

omit [AllocModel] hpre in
/-- A walk writing nothing keeps every word. -/
theorem walk0 [XHostV] {d d' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d [(F m, 5920)] vars ret) S d') (hwf : (Env.ofMachine d [(F m, 5920)] vars ret).WF)
    (hw : writesWithin S [] = true) (a : BitVec 64) : word d'.dmem a = word d.dmem a :=
  (frR hm hwf hw (r := 0) rfl rfl).word fun _ _ ⟨_, hp, _⟩ => by simp at hp

omit [AllocModel] hpre in
/-- A frame word after a walk: the value the walk leaves. -/
theorem fwdW [XHostV] {d d' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d [(F m, 5920)] vars ret) S d') (hwf : (Env.ofMachine d [(F m, 5920)] vars ret).WF)
    (hrg : S.regions = [5920]) (o : Nat) (ho : o + 8 ≤ 5888) :
    fwd m d'.dmem o = (loadSym S.mem 0 (o + 32) 8).eval (Env.ofMachine d [(F m, 5920)] vars ret) := by
  unfold fwd
  rw [← f_g]
  exact hm.word hwf (r := 0) (sz := 5920) (by rw [hrg]; rfl) rfl (by omega_only [ho])

/-- The runs' block misses the stack. -/
theorem runs_out {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState} (hB : Body m t d0 A st) (hr : rgN m ≠ 0) :
    (A.rp.toNat + 3136 * rgN m ≤ (Z m).toNat ∨ (Z m).toNat + (stack + 8200) ≤ A.rp.toNat) ∧
      A.rp.toNat + 3136 * rgN m ≤ 2 ^ 64 := by
  have hb := hB.heap.rb hr
  have ha := apart_fresh (hpre.kMap.of_kept hB.k0) hpre.kNw (by omega_only []) hb.fresh hb.nw
    (by omega_only [hr])
  have hw := hb.nw
  unfold Apart at ha
  unfold NoWrap at hw
  exact ⟨by omega_only [ha], hw⟩

end

end

end X86.Pilot.NC35FinRingKit
