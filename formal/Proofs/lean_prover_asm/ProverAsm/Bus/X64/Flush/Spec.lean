module

public import ProverAsm.Bus.X64.Flush.Mem
public import ProverX64V3Clmul.Block
public import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverX64V3Clmul.Code.Bus.MessageFlush
public import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageFlush
public meta import ProverAsm.Bus.X64.Flush.Prod
public meta import ProverAsm.Bus.X64.Flush.Entry
public meta import ProverX64V3Clmul.Pool.Basic
public meta import Bridge.ProverAsm.Statement.Bus.Layout
import all ProverAsm.Contract.Bus.Callees
import all ProverAsm.Contract.Bus.Lanes

/-!
# `vertical::Message::flush`'s contract

**`flush_spec`**: the ingested `Message::flush`, placed anywhere in the program, meets `FlushSpec`
(`Contract/Bus/Callees.lean`) for any stack. Its six blocks run on Kraken's semantics in turn
(`eventually_of_directives`): the loads (`l_spec`), the zeroing (`z_spec`), the scalars (`s_spec`, the bounds check
never failing), the reductions (`r_spec`), the products and the stores (`h_spec`), the return (`t_spec`). The memory
the contract states as bytes is read and written through `Flush.Mem`. No block touches the direction flag, so the
final state's is the entry's by `rfl`.
-/

namespace ProverAsm.Bus.X64.Flush

open NativeRustcX64 Kraken.X64 LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes ProverAsm.FieldE
  ProverAsm.FieldLanes64 ProverAsm.FieldLanes64.Tactic ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Commit
  ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Runtime ProverX64V3Clmul ProverX64V3Clmul.Pool
  ProverX64V3Clmul.Bus.MessageFlush ProverAsm.Model.Gkr ProverAsm.Model.Gkr.Vertical

public section

/-! ## The blocks in the code -/

theorem code_len : code.length = 242 := by heavy_decide
theorem lProg_eq : slice code 0 13 = lProg := by heavy_decide
theorem zProg_eq : slice code 13 13 = zProg := by heavy_decide
theorem sProg_eq : slice code 26 7 = sProg := by heavy_decide
theorem rProg_eq : slice code 33 95 = rProg := by heavy_decide
theorem hProg_eq : slice code 128 106 = hProg := by heavy_decide
theorem tProg_eq : slice code 234 2 = tProg := by heavy_decide

theorem lProg_length : lProg.length = 13 := by heavy_decide
theorem zProg_length : zProg.length = 13 := by heavy_decide
theorem sProg_length : sProg.length = 7 := by heavy_decide
theorem rProg_length : rProg.length = 95 := by heavy_decide
theorem hProg_length : hProg.length = 106 := by heavy_decide
theorem tProg_length : tProg.length = 2 := by heavy_decide

theorem table_val : Int.ofBytes ((reduceNibbles ++ reduceNibbles).drop 0 |>.take 32) =
    ((gSpillTable .W256).toNat : Int) := by
  heavy_decide

section
variable [Host]

/-- **A block placed at `k`**, `N` directives, run on Kraken's semantics into a state from which the machine
inevitably reaches `G`. -/
theorem block_then {ds : List Directive} {k N : Nat} (hk : ds.IsInfixAt Host.prog k) (hN : ds.length = N)
    {s : MachineData} {G : MachineState → Prop}
    (h : (Directives.interp (List.zipWith Kraken.Sized.mk ds (List.ofFn fun i : Fin N ↦ Host.layout.size (k + i.val)))
      s (Host.addrOf k) (fun a s' ↦ .done ⟨s', a⟩)).All (Eventually (step1 Host.exe) G)) :
    Eventually (step1 Host.exe) G ⟨s, Host.addrOf k⟩ := by
  subst hN
  refine eventually_trans _ _ _ _ (eventually_of_directives hk ?_) fun _ h ↦ h
  rwa [sizesFrom_eq_ofFn]

/-- Where a block placed at `k` ends. -/
theorem block_end {ds : List Directive} {k N : Nat} (hk : ds.IsInfixAt Host.prog k) (hN : ds.length = N) :
    (List.ofFn fun i : Fin N ↦ Host.layout.size (k + i.val)).foldl (fun p n ↦ p + Int64.ofNat n) (Host.addrOf k) =
      Host.addrOf (k + N) := by
  subst hN
  rw [← sizesFrom_eq_ofFn, foldl_sizesFrom hk]

end

/-- **What `flush` leaves**: with the sums zeroed and the stored registers the limbs of the new total, the message
is `Message.flush`'s, memory changed only in its first 480 bytes, every byte still data memory. -/
theorem post_fin {S : Nat} {eq : SplitEq} {msg : Message} {m : MachineData} {V : Fin 3 → BitVec 256}
    (htot : EsAt m.dmem (off (reg m .rdi) 384) (List.ofFn msg.total))
    (hblkU : UsizeAt m.dmem (off (reg m .rdi) 480) msg.block)
    (hV : V = tquads (tq (Message.flush eq msg).total)) :
    MessageAt (fin m.dmem (reg m .rdi) V) (reg m .rdi) (Message.flush eq msg) ∧
      SameOutside m.dmem (fin m.dmem (reg m .rdi) V) (fun p ↦ InRange (reg m .rdi) 480 p ∨ scratch m S p) ∧
      Kept m.dmem (fin m.dmem (reg m .rdi) V) := by
  refine ⟨?_, fun p hp ↦ get?_fin_out V ?_, kept_fin _ V⟩
  swap
  · simp only [not_or, InRange] at hp
    omega
  unfold MessageAt Sum4At EsAt UsizeAt
  refine ⟨fun i ↦ ⟨Sum4.zero, fun j hj ↦ ?_, Sum4.reduce_zero⟩, ⟨?_, ?_⟩, ⟨hblkU.1, fun j hj ↦ ?_⟩⟩
  · have hi := i.isLt
    have hj96 : j < 96 := by simpa only [regBytes_zero, List.length_replicate] using hj
    simp only [regBytes_zero, List.getElem_replicate]
    have hi96 : 96 * i.val + j < 384 := by omega
    rw [get?_fin_zero V (by rw [off_off_sub, Nat.mod_eq_of_lt (by omega)]; exact hi96)]
  · rw [List.length_ofFn]
    simpa using htot.1
  · rw [esBytes, ← hV]
    exact bytesAt_fin _ _ V
  · have hj' : j < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hj
    rw [get?_fin_out V (by rw [off_off_sub]; omega)]
    exact hblkU.2 j hj

section
variable [Host] {k : Nat}

set_option maxHeartbeats 1000000 in
/-- **`Message::flush` meets its contract**, for any stack. -/
theorem flush_spec (hp : Placed code k) (S : Nat) : FlushSpec S := by
  unfold FlushSpec SpecOrStop
  intro eq msg m hpre
  obtain ⟨hst, ⟨hsums, htot, hblkU⟩, hal, hblk, ⟨e, heU, ⟨-, ⟨q, hvq, hesq⟩, -⟩, -, heap, hhi⟩, hoff, htab, hapt⟩ :=
    hpre
  obtain ⟨-, -, hqU, hlenU, -⟩ := id hvq
  choose sm hsb hsr using hsums
  have hlen : msg.block < eq.hi.toList.length := by simpa using hblk
  set rdi := reg m .rdi with hrdi
  -- The blocks' places.
  have hk0 : lProg.IsInfixAt Host.prog k := by
    have := hp.1.slice' 0 13 (by rw [code_len]; decide)
    rwa [lProg_eq, Nat.add_zero] at this
  have hk1 : zProg.IsInfixAt Host.prog (k + 13) := zProg_eq ▸ hp.1.slice' 13 13 (by rw [code_len]; decide)
  have hk2 : sProg.IsInfixAt Host.prog (k + 26) := sProg_eq ▸ hp.1.slice' 26 7 (by rw [code_len]; decide)
  have hk3 : rProg.IsInfixAt Host.prog (k + 33) := rProg_eq ▸ hp.1.slice' 33 95 (by rw [code_len]; decide)
  have hk4 : hProg.IsInfixAt Host.prog (k + 128) := hProg_eq ▸ hp.1.slice' 128 106 (by rw [code_len]; decide)
  have hk5 : tProg.IsInfixAt Host.prog (k + 234) := tProg_eq ▸ hp.1.slice' 234 2 (by rw [code_len]; decide)
  -- The return address.
  have hS : S ≤ (rspOf m).toNat := hst.1
  have hSlt : S < 2 ^ 64 := by have := (rspOf m).isLt; omega
  have hrspN : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlt]
    have := hst.2.1
    omega
  have hrspE : ∀ i, rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) = rspOf m + BitVec.ofNat 64 i :=
    fun i ↦ by rw [← NativeRustcX64.Hasher.add_ofNat_add, BitVec.sub_add_cancel]
  obtain ⟨v, hv⟩ := loadInt_some (d := m.dmem) (a := rspOf m) (n := 8) fun i hi ↦ by
    have := hst.2.2 (S + i) (by omega)
    rwa [hrspE] at this
  -- The sums' registers and their loads.
  let W : Fin 12 → BitVec 256 := ![(sm 0).regs 0, (sm 0).regs 1, (sm 0).regs 2, (sm 1).regs 0, (sm 1).regs 1,
    (sm 1).regs 2, (sm 2).regs 0, (sm 2).regs 1, (sm 2).regs 2, (sm 3).regs 0, (sm 3).regs 1, (sm 3).regs 2]
  have hw : ∀ (i : Fin 4) (c : Fin 3), Mem.loadInt m.dmem (rdi + BitVec.ofNat 64 (96 * i.val + 32 * c.val)) 32 =
      some (((sm i).regs c).toNat : Int) := fun i c ↦ by
    rw [← NativeRustcX64.Hasher.add_ofNat_add]
    exact loadInt_regBytes (hsb i) c
  -- The memory after the zeroing.
  let D := zst m.dmem rdi 12
  have hDtot : BytesAt D (rdi + BitVec.ofNat 64 384) (regBytes (tquads (tq msg.total))) := by
    rw [← esBytes]
    exact bytesAt_zst htot.2 fun i hi ↦ by
      rw [length_esBytes, List.length_ofFn] at hi
      rw [off_off_sub]
      omega
  have heap' : ∀ c i, c + i < 80 → 384 ≤ (e + BitVec.ofNat 64 c + BitVec.ofNat 64 i - rdi).toNat := fun c i h ↦ by
    have := heap (e + BitVec.ofNat 64 c + BitVec.ofNat 64 i) (by unfold InRange; rw [off_off_sub]; omega)
    unfold InRange at this
    omega
  have hhiD : BytesAt D q (eq.hi.toList.flatMap E.toBytes) := bytesAt_zst hesq.2 fun i hi ↦ by
    rw [length_esBytes] at hi
    have hq := hesq.1
    unfold NoWrap at hq
    have := hhi (q + BitVec.ofNat 64 i) ⟨q, ⟨hvq, hesq⟩, by unfold InRange; rw [off_sub]; simp at hi ⊢; omega⟩
    unfold InRange at this
    omega
  obtain ⟨⟨hTb, hTal⟩, -, hTnw, -⟩ := htab _ (List.mem_singleton_self _)
  have hTap := hapt _ (List.mem_singleton_self _)
  have hTD : Mem.loadInt D (Kraken.label! ".LCPI404_0").toBitVec 32 = some ((gSpillTable .W256).toNat : Int) := by
    have := ProverAsm.Contract.Bus.Callees.loadInt_of_bytesAt (o := 0) (n := 32)
      (bytesAt_zst hTb fun i hi ↦ le_trans (by decide) (le_sub_of_apart hTap
        (by have := hoff.1; unfold NoWrap at this ⊢; omega) hTnw hi)) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, table_val] at this
  have hTal' : isAligned 32 (Kraken.label! ".LCPI404_0").toBitVec = true := by
    have h32 : tableAlign ".LCPI404_0" = 32 := by decide
    simp only [h32] at hTal
    simp [isAligned, hTal]
  -- The factor `hi[block]`, the reduced sums, the new total.
  let hiE := eq.hi.toList[msg.block]'hlen
  let x : Fin 3 → BitVec 64 := ![hiE.c0.lane.toBitVec, hiE.c1.lane.toBitVec, hiE.c2.lane.toBitVec]
  let q' : Fin 12 → Fin 4 → BitVec 64 := fun k j ↦ (W k).lane 64 j
  have hr : ∀ i : Fin 4, (rF (red q') i).toE = msg.sums i := by
    intro i
    fin_cases i
    exacts [(toE_red (sm 0)).trans (hsr 0), (toE_red (sm 1)).trans (hsr 1), (toE_red (sm 2)).trans (hsr 2),
      (toE_red (sm 3)).trans (hsr 3)]
  have hgd : eq.hi.getD msg.block 0 = hiE := by simp [hiE, Array.getD, hblk]
  have htf : (fun i ↦ msg.total i + (hF x).toE * (rF (red q') i).toE) = (Message.flush eq msg).total := by
    funext i
    rw [hr i]
    show msg.total i + hiE * msg.sums i = msg.total i + eq.hi.getD msg.block 0 * msg.sums i
    rw [hgd]
  have hVeq : hRes x (red q') (tq msg.total) = tquads (tq (Message.flush eq msg).total) := by
    rw [hRes_eq, htf]
  -- The run.
  rw [show Kraken.label! flushLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl, Nat.add_zero]
  refine block_then hk0 lProg_length (l_spec _ m _ _ _ W (hw 0 0) (hw 0 1) (hw 0 2) (hw 1 0) (hw 1 1) (hw 1 2)
    (hw 2 0) (hw 2 1) (hw 2 2) (hw 3 0) (hw 3 1) (hw 3 2) hal fun z h4 h3 h6 h8 h7 h9 h10 h5 h2 h11 h1 h0 ↦ ?_)
  simp only [Kraken.Effects.All]
  rw [block_end hk0 lProg_length]
  refine block_then hk1 zProg_length (z_spec _ _ _ _ _ ?_ hal fun z' e4 e3 e6 e8 e7 e9 e10 e5 e2 e11 e1 e0 ↦ ?_)
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have hs : ∀ {a : BitVec 64} {n : Nat} {v : Int}, Mem.loadInt m.dmem a n = some v →
        (Mem.loadInt m.dmem a n).isSome := fun h ↦ by rw [h]; rfl
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hs (hw 0 0), hs (hw 0 1), hs (hw 0 2), hs (hw 1 0), hs (hw 1 1), hs (hw 1 2), hs (hw 2 0), hs (hw 2 1),
      hs (hw 2 2), hs (hw 3 0), hs (hw 3 1), hs (hw 3 2)]
  simp only [Kraken.Effects.All]
  rw [block_end hk1 zProg_length, show k + 13 + 13 = k + 26 from rfl]
  refine block_then hk2 sProg_length (s_spec _ _ _ _ _ (BitVec.ofNat 64 msg.block) e q
    (BitVec.ofNat 64 eq.hi.size) ?_ ?_ ?_ ?_ ?_ fun st ↦ ?_)
  · show Mem.loadInt D (rdi + BitVec.ofNat 64 480) 8 = some ((BitVec.ofNat 64 msg.block).toNat : Int)
    rw [loadInt_zst fun i _ ↦ by rw [off_off_sub]; omega, loadInt_usize hblkU, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hblkU.1]
  · show Mem.loadInt D (rdi + BitVec.ofNat 64 488) 8 = some (e.toNat : Int)
    rw [loadInt_zst fun i _ ↦ by rw [off_off_sub]; omega, loadInt_usize heU]
  · show Mem.loadInt D (e + BitVec.ofNat 64 40) 8 = some ((BitVec.ofNat 64 eq.hi.size).toNat : Int)
    have := loadInt_usize hlenU
    simp only [off] at this
    rw [NativeRustcX64.Hasher.add_ofNat_add, show 24 + 16 = 40 from rfl] at this
    have hlt := hlenU.1
    rw [Array.length_toList] at this hlt
    rw [loadInt_zst fun i hi ↦ heap' 40 i (by omega), this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · show Mem.loadInt D (e + BitVec.ofNat 64 32) 8 = some (q.toNat : Int)
    have := loadInt_usize hqU
    simp only [off] at this
    rw [NativeRustcX64.Hasher.add_ofNat_add, show 24 + 8 = 32 from rfl] at this
    rw [loadInt_zst fun i hi ↦ heap' 32 i (by omega), this]
  · have hlt := hlenU.1
    rw [Array.length_toList] at hlt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblkU.1, Nat.mod_eq_of_lt hlt]
    exact hblk
  simp only [Kraken.Effects.All]
  rw [block_end hk2 sProg_length, show k + 26 + 7 = k + 33 from rfl]
  refine block_then hk3 rProg_length (r_spec _ _ _ _ _ q' (lo_of (e4.trans h4)) (hi_of (e4.trans h4))
    (lo_of (e3.trans h3)) (hi_of (e3.trans h3)) (lo_of (e6.trans h6)) (hi_of (e6.trans h6))
    (lo_of (e8.trans h8)) (hi_of (e8.trans h8)) (lo_of (e7.trans h7)) (hi_of (e7.trans h7))
    (lo_of (e9.trans h9)) (hi_of (e9.trans h9)) (lo_of (e10.trans h10)) (hi_of (e10.trans h10))
    (lo_of (e5.trans h5)) (hi_of (e5.trans h5)) (lo_of (e2.trans h2)) (hi_of (e2.trans h2))
    (lo_of (e11.trans h11)) (hi_of (e11.trans h11)) (lo_of (e1.trans h1)) (hi_of (e1.trans h1))
    (lo_of (e0.trans h0)) (hi_of (e0.trans h0)) hTD hTal' fun z'' m0 m9 m7 m8 m5 m1 m2 ↦ ?_)
  simp only [Kraken.Effects.All]
  rw [block_end hk3 rProg_length, show k + 33 + 95 = k + 128 from rfl]
  have hx : ∀ (j : Fin 3) (d : Int64), d.toBitVec = BitVec.ofNat 64 (8 * j.val) →
      Mem.loadInt D (addrIdx q (BitVec.ofNat 64 msg.block * 3) 8 d) 8 = some ((x j).toNat : Int) := by
    intro j d hd
    rw [addrIdx_eq _ _ j.val d hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblkU.1, loadInt_limb hhiD hlen j]
    fin_cases j <;> rfl
  have ht : ∀ c : Fin 3, Mem.loadInt D (rdi + BitVec.ofNat 64 (384 + 32 * c.val)) 32 =
      some ((tquads (tq msg.total) c).toNat : Int) := fun c ↦ by
    rw [← NativeRustcX64.Hasher.add_ofNat_add]
    exact loadInt_regBytes hDtot c
  refine block_then hk4 hProg_length (h_spec _ _ _ _ _ (red q') m0 m9 m7 m8 m5 m1 m2 x (hx 0 0 rfl) (hx 1 8 rfl)
    (hx 2 16 rfl) (tq msg.total) (ht 0) (ht 1) (ht 2) hal fun z3 V hV ↦ ?_)
  simp only [Kraken.Effects.All]
  rw [block_end hk4 hProg_length, show k + 128 + 106 = k + 234 from rfl]
  have hVf : V = tquads (tq (Message.flush eq msg).total) := hV.trans hVeq
  have hfin : Mem.loadInt (fin m.dmem rdi V) (rspOf m) 8 = some v := by
    rw [loadInt_congr fun i hi ↦ get?_fin_out V (by
      rw [← hrspE i]
      exact le_trans (by decide) (le_sub_of_apart hoff.2 hoff.1 hrspN (by omega))), hv]
  refine block_then hk5 tProg_length (t_spec _ _ _ _ _ v hfin ?_)
  simp only [Kraken.Effects.All]
  obtain ⟨hM, hO, hK⟩ := post_fin (S := S) htot hblkU hVf
  refine .done _ (.inl ⟨?_, rfl, hM, hO, ⟨fun r hr ↦ ?_, hK⟩, rfl⟩)
  · show Int64.ofBitVec (BitVec.ofInt 64 v) = retOf m
    rw [retOf, hv]
    rfl
  · cases r <;> first | rfl | exact absurd hr (by decide)

end

end

#guard_axioms flush_spec

end ProverAsm.Bus.X64.Flush
