module

public import X86.Pilot.SweepRV2Program
public import X86.Pilot.ImageFacts

/-!
# `replay_whir` over the loaded image

`derive_config`'s table `WHIR_QUERIES` (at `WdcModel.tL`, 60 entries of 16 bytes: a slice's label and its length, rows
by rate from 1, entries by `log_n` from 16) and each slice's counts, decided against the image: at every admitted shape
each query count is from 1 to `2 ^ 20` (`qv_of`), `RV2.Pre`'s `qv`. `PreI`: `RV2.Pre` with `qv` replaced by
`ImageLoaded`; `replayWhirImg`: `replay_whir`'s contract over it.
-/

namespace X86.Pilot.NewCall0CQv

open X86 X86.Code X86.Sym X86.Pilot.ImageFacts
open X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.RV2 (selfOf prOf lenN baseOf wpOf RO Shp qlOf qpOf entOf rOf nOf)
open X86.Pilot.SkipScalars (elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)

@[expose] public section

/-- `WHIR_QUERIES`' entries: each slice's label and length. -/
def ents : List (Label × Nat) := [
  (".Lanon.2786522f2625", 3), (".Lanon.e9f0223d2fa8", 3),
  (".Lanon.76c97ba07586", 3), (".Lanon.c5950975b986", 3),
  (".Lanon.fc5727fd9e69", 4), (".Lanon.be09f9ffc523", 4),
  (".Lanon.edff54fef1c6", 4), (".Lanon.f8b7fb2547fa", 4),
  (".Lanon.0995d48daca8", 5), (".Lanon.782f4e5a319b", 5),
  (".Lanon.2eb8277a3cfe", 5), (".Lanon.2eb8277a3cfe", 5),
  (".Lanon.a1a046c5d508", 6), (".Lanon.f02a03995a72", 6),
  (".Lanon.f02a03995a72", 6), (".Lanon.6a7b1cc3e06c", 3),
  (".Lanon.11c6eeedf777", 3), (".Lanon.0bd2f27e4c87", 3),
  (".Lanon.9ac426028ee5", 3), (".Lanon.56b3e54627d8", 4),
  (".Lanon.f8d5577c74f1", 4), (".Lanon.eaccf4c4bffc", 4),
  (".Lanon.a5081add2013", 4), (".Lanon.672fb22b7c0b", 5),
  (".Lanon.6fde043e6cf4", 5), (".Lanon.6fde043e6cf4", 5),
  (".Lanon.6fde043e6cf4", 5), (".Lanon.f0a29c90c644", 6),
  (".Lanon.f0a29c90c644", 6), (".Lanon.f0a29c90c644", 6),
  (".Lanon.e5da9e292788", 3), (".Lanon.f30fbe0cb32f", 3),
  (".Lanon.3351bdcc888e", 3), (".Lanon.4a91c7efbf2b", 3),
  (".Lanon.185f6e8837ec", 4), (".Lanon.d5b89f8caba6", 4),
  (".Lanon.d5b89f8caba6", 4), (".Lanon.2d356e976c45", 4),
  (".Lanon.3f2831b33a72", 5), (".Lanon.980ad457144f", 5),
  (".Lanon.980ad457144f", 5), (".Lanon.980ad457144f", 5),
  (".Lanon.e94aab5bd8ff", 6), (".Lanon.11ed89d6cea2", 6),
  (".Lanon.e94aab5bd8ff", 6), (".Lanon.bf2426834171", 3),
  (".Lanon.df45054c0c8f", 3), (".Lanon.f1fe652b92b2", 3),
  (".Lanon.9fd69e8d751e", 3), (".Lanon.f37637ab0884", 4),
  (".Lanon.c8eedda684ff", 4), (".Lanon.f191bc217aa2", 4),
  (".Lanon.f191bc217aa2", 4), (".Lanon.20572012b20c", 5),
  (".Lanon.122c98d1528e", 5), (".Lanon.122c98d1528e", 5),
  (".Lanon.122c98d1528e", 5), (".Lanon.d5777f82ef5f", 6),
  (".Lanon.a48f1e9c2311", 6), (".Lanon.a48f1e9c2311", 6)
]

/-- The table's directives after its label: per entry the slice's address, then its length. -/
def tabDs : List (Label × Nat) → List Directive
  | [] => []
  | p :: ps => .word 8 (.label p.1) :: .byteArray ⟨(leBytesOf 8 (BitVec.ofNat 64 p.2)).toArray⟩ :: tabDs ps

/-- The table's words: entry `t`'s label address and length. -/
theorem tab_words [Labels] {d : DataMem} : ∀ {ps : List (Label × Nat)} {a : Int64}, DirsAt d a (tabDs ps) →
    ∀ t (ht : t < ps.length), word d (a.toBitVec + BitVec.ofNat 64 (16 * t)) = (Labels.label ps[t].1).toBitVec ∧
      word d (a.toBitVec + BitVec.ofNat 64 (16 * t + 8)) = BitVec.ofNat 64 ps[t].2
  | [], _, _, t, ht => absurd ht (Nat.not_lt_zero _)
  | p :: ps, a, ⟨h1, h2, h3⟩, t, ht => by
    cases t with
    | zero =>
      refine ⟨?_, ?_⟩
      · have hw := word_of_bytesAt h1 (by simp [leBytesOf])
        rw [List.take_of_length_le (by simp [leBytesOf]), ofBytes_leBytesOf, BitVec.ofNat_toNat,
          BitVec.setWidth_eq] at hw
        simpa [ConstExpr.interp] using hw
      · have hb : BytesAt d (a.toBitVec + BitVec.ofNat 64 8) (leBytesOf 8 (BitVec.ofNat 64 p.2)) := by
          have := h2
          rwa [toBitVec_add_ofNat, ByteArray.data, List.toList_toArray] at this
        have hw := word_of_bytesAt hb (by simp [leBytesOf])
        rw [List.take_of_length_le (by simp [leBytesOf]), ofBytes_leBytesOf, BitVec.ofNat_toNat,
          BitVec.setWidth_eq] at hw
        simpa using hw
    | succ t =>
      have hs : (⟨(leBytesOf 8 (BitVec.ofNat 64 p.2)).toArray⟩ : ByteArray).size = 8 := by
        simp [ByteArray.size, leBytesOf]
      have ha : (a + Int64.ofNat 8 + Int64.ofNat 8).toBitVec = a.toBitVec + BitVec.ofNat 64 16 := by
        rw [toBitVec_add_ofNat, toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hs] at h3
      obtain ⟨e1, e2⟩ := tab_words h3 t (by simpa using ht)
      rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add] at e1 e2
      rw [show 16 * (t + 1) = 16 + 16 * t by omega, show 16 + 16 * t + 8 = 16 + (16 * t + 8) by omega]
      exact ⟨e1, e2⟩

/-- A slice's counts: `8 n` bytes, each little-endian word from 1 to `2 ^ 20`. -/
def cntOk (bs : List UInt8) (n : Nat) : Bool :=
  decide (8 * n ≤ bs.length) && (List.range n).all fun j =>
    decide (1 ≤ Nat.ofBytes ((bs.drop (8 * j)).take 8) ∧ Nat.ofBytes ((bs.drop (8 * j)).take 8) ≤ 2 ^ 20)

theorem ents_len : ents.length = 60 := rfl

/-- The table's directives in the image. -/
theorem tab_dirs : (image.find WdcModel.tL).map (·.1) = some (.label WdcModel.tL :: tabDs ents) := by
  decide +kernel

/-- Every slice's counts, in the image. -/
theorem ents_ok : ents.all (fun p => cntOk (image.bytesOf p.1) p.2) = true := by decide +kernel

section

variable [XHostV] {m : MachineData}

/-- **The query counts from the image**: at an admitted shape, each from 1 to `2 ^ 20`, `RV2.Pre`'s `qv`. -/
theorem qv_of (h : ImageLoaded m) : Shp m → ∀ j < qlOf m,
    1 ≤ (word m.dmem (qpOf m + BitVec.ofNat 64 (8 * j))).toNat ∧
      (word m.dmem (qpOf m + BitVec.ofNat 64 (8 * j))).toNat ≤ 2 ^ 20 := by
  intro hs j hj
  obtain ⟨hr1, hr4, hn1, hn4⟩ := hs
  have ht0 : 15 * (rOf m - 1) + (nOf m - 16) < 60 := by omega
  have hd := Loaded.dirsAt h tab_dirs
  have he : entOf m = (Labels.label WdcModel.tL).toBitVec +
      BitVec.ofNat 64 (16 * (15 * (rOf m - 1) + (nOf m - 16))) := by
    simp only [entOf, WdcModel.T]
    congr 2
    omega
  generalize 15 * (rOf m - 1) + (nOf m - 16) = t at ht0 he
  have ht : t < ents.length := by rw [ents_len]; exact ht0
  obtain ⟨hw0, hw1⟩ := tab_words (ps := ents) hd t ht
  have hq : qpOf m = (Labels.label (ents[t]'ht).1).toBitVec := by rw [qpOf, he, hw0]
  have hall : ∀ p ∈ ents, p.2 ≤ 6 := by decide +kernel
  have hl : qlOf m = (ents[t]'ht).2 := by
    have hlt := hall _ (List.getElem_mem ht)
    rw [qlOf, RV2.qlW, he, BitVec.add_assoc, ← BitVec.ofNat_add, hw1, BitVec.toNat_ofNat]
    omega
  have hok : cntOk (image.bytesOf (ents[t]'ht).1) (ents[t]'ht).2 = true :=
    List.all_eq_true.mp ents_ok _ (List.getElem_mem ht)
  rw [hl] at hj
  generalize ents[t]'ht = p at hq hj hok
  simp only [cntOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨hlen, hc⟩ := hok
  have hb := (Loaded.bytesOf h p.1).drop (8 * j)
  have hw := word_of_bytesAt hb (by simp; omega)
  have hv := hc j hj
  rw [hq, hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hv

end

section

variable [AllocModel] [XHostV]

/-- `RV2.Pre` with `qv` replaced by the loaded image. -/
structure PreI (m : MachineData) : Prop where
  stk : Stk 1400 m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  sM : Mapped m.dmem (selfOf m) 360
  sN : NoWrap (selfOf m) 360
  sW : Apart (selfOf m) 360 (RV2.W m) (stack + 1408)
  sG : Apart (selfOf m) 360 base size
  pr : RO m (prOf m) 48
  el : ∀ i < lenN m, RO m (elemAt (baseOf m) i) 16
  elP : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (prOf m) 48
  hd : ∀ o < (wpOf m).oc, RO m ((wpOf m).hd o) 24
  hdP : ∀ o < (wpOf m).oc, Apart ((wpOf m).hd o) 24 (prOf m) 48
  pp : ∀ o < (wpOf m).oc, RO m ((wpOf m).pp o) (56 * (wpOf m).pl o)
  ppE : ∀ o < (wpOf m).oc, (wpOf m).pl o = 0 → (wpOf m).pp o = 8 ∨ Mapped m.dmem ((wpOf m).pp o) 1
  rc : RO m (tbl rcL) 192
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rho : RO m (tbl rhoL) 100
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  pi : RO m (tbl piL) 200
  piAt : BytesAt m.dmem (tbl piL) piBytes
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  tab : RO m WdcModel.T 960
  t0 : WdcModel.T ≠ 0
  qs : Shp m → RO m (qpOf m) (8 * qlOf m)
  img : ImageLoaded m

theorem pre_of {m : MachineData} (h : PreI m) : RV2.Pre m :=
  ⟨h.stk, h.al, h.ground, h.n4, h.sM, h.sN, h.sW, h.sG, h.pr, h.el, h.elP, h.hd, h.hdP, h.pp, h.ppE, h.rc, h.rcAt,
    h.rcLo, h.rho, h.rhoAt, h.pi, h.piAt, h.rhoPi, h.tab, h.t0, h.qs, qv_of h.img⟩

end

end

end X86.Pilot.NewCall0CQv

namespace X86.Pilot

@[expose] public section

/-- **`verifier::whir::replay_whir` over the loaded image**: `replayWhir` with the query counts' bounds taken from
`derive_config`'s table in the image. -/
theorem replayWhirImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_replay_whir_ccdce52b.offset) NewCall0CQv.PreI RV2.Post :=
  Spec.pre (replayWhir h hlibc) fun _ hm => NewCall0CQv.pre_of hm

end

end X86.Pilot
