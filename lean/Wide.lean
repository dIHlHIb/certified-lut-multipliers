import Std.Tactic.BVDecide

namespace Products
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
-- I0 is the least significant address bit. O5 forces I5 to zero.
def lut (init : BitVec 64) (i0 i1 i2 i3 i4 i5 : BitVec 1) : BitVec 1 :=
  (init >>> (i5 ++ i4 ++ i3 ++ i2 ++ i1 ++ i0)).extractLsb' 0 1

-- The full sum fits in 8 bits even with no omitted terms (15 * 7).
def selected (a b c x : BitVec 4) (y : BitVec 3) : BitVec 8 :=
  (x &&& a).zeroExtend 8 * (y.extractLsb' 0 1).zeroExtend 8 +
  (x &&& b).zeroExtend 8 * (y.extractLsb' 1 1).zeroExtend 8 * 2 +
  (x &&& c).zeroExtend 8 * (y.extractLsb' 2 1).zeroExtend 8 * 4

def mul43_uu (x : BitVec 4) (y : BitVec 3) : BitVec 7 :=
  -- share
  let t0_0 : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let h : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- low
  let t0_1 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 0
  let t0_2 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 1
  -- bit3
  let t0_3 : BitVec 1 := lut 0x54B46CCC38F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- high
  let t0_4 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 0
  let t0_5 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 1
  let c0_0 : BitVec 1 := 0
  let t1_0 : BitVec 1 := t0_0
  let t1_1 : BitVec 1 := t0_1
  let t1_2 : BitVec 1 := t0_2
  -- row0_0
  let t1_3 : BitVec 1 := lut 0xEA80EA80956A956A t0_3 (y.extractLsb' 0 1) (x.extractLsb' 3 1) c0_0 0 0
  let c0_1 : BitVec 1 := lut 0xEA80EA80956A956A t0_3 (y.extractLsb' 0 1) (x.extractLsb' 3 1) c0_0 0 1
  -- row0_1
  let t1_4 : BitVec 1 := lut 0xEA80EA80956A956A t0_4 (y.extractLsb' 1 1) (x.extractLsb' 3 1) c0_1 0 0
  let c0_2 : BitVec 1 := lut 0xEA80EA80956A956A t0_4 (y.extractLsb' 1 1) (x.extractLsb' 3 1) c0_1 0 1
  -- row0_2
  let t1_5 : BitVec 1 := lut 0xEA80EA80956A956A t0_5 (y.extractLsb' 2 1) (x.extractLsb' 3 1) c0_2 0 0
  let t1_6 : BitVec 1 := lut 0xEA80EA80956A956A t0_5 (y.extractLsb' 2 1) (x.extractLsb' 3 1) c0_2 0 1
  let p_0 : BitVec 1 := t1_0
  let p_1 : BitVec 1 := t1_1
  let p_2 : BitVec 1 := t1_2
  let p_3 : BitVec 1 := t1_3
  let p_4 : BitVec 1 := t1_4
  let p_5 : BitVec 1 := t1_5
  let p_6 : BitVec 1 := t1_6
  p_6 ++ p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : mul43_uu x y = (x.zeroExtend 7) * (y.zeroExtend 7) := by
  unfold mul43_uu lut
  bv_decide

theorem mul43_uu_correct : ∀ (x : BitVec 4) (y : BitVec 3), mul43_uu x y = (x.zeroExtend 7) * (y.zeroExtend 7) := by
  decide +kernel
#print axioms mul43_uu_correct

def mul53_uu (x : BitVec 5) (y : BitVec 3) : BitVec 8 :=
  -- share
  let t0_0 : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let h : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- low
  let t0_1 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 0
  let t0_2 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 1
  -- bit3
  let t0_3 : BitVec 1 := lut 0x54B46CCC38F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- high
  let t0_4 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 0
  let t0_5 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 1
  let c0_0 : BitVec 1 := 0
  let t1_0 : BitVec 1 := t0_0
  let t1_1 : BitVec 1 := t0_1
  let t1_2 : BitVec 1 := t0_2
  -- row0_0
  let t1_3 : BitVec 1 := lut 0xEA80EA80956A956A t0_3 (y.extractLsb' 0 1) (x.extractLsb' 3 1) c0_0 0 0
  let c0_1 : BitVec 1 := lut 0xEA80EA80956A956A t0_3 (y.extractLsb' 0 1) (x.extractLsb' 3 1) c0_0 0 1
  -- row0_1
  let t1_4 : BitVec 1 := lut 0xEA80EA80956A956A t0_4 (y.extractLsb' 1 1) (x.extractLsb' 3 1) c0_1 0 0
  let c0_2 : BitVec 1 := lut 0xEA80EA80956A956A t0_4 (y.extractLsb' 1 1) (x.extractLsb' 3 1) c0_1 0 1
  -- row0_2
  let t1_5 : BitVec 1 := lut 0xEA80EA80956A956A t0_5 (y.extractLsb' 2 1) (x.extractLsb' 3 1) c0_2 0 0
  let t1_6 : BitVec 1 := lut 0xEA80EA80956A956A t0_5 (y.extractLsb' 2 1) (x.extractLsb' 3 1) c0_2 0 1
  let c1_0 : BitVec 1 := 0
  let t2_0 : BitVec 1 := t1_0
  let t2_1 : BitVec 1 := t1_1
  let t2_2 : BitVec 1 := t1_2
  let t2_3 : BitVec 1 := t1_3
  -- row1_0
  let t2_4 : BitVec 1 := lut 0xEA80EA80956A956A t1_4 (y.extractLsb' 0 1) (x.extractLsb' 4 1) c1_0 0 0
  let c1_1 : BitVec 1 := lut 0xEA80EA80956A956A t1_4 (y.extractLsb' 0 1) (x.extractLsb' 4 1) c1_0 0 1
  -- row1_1
  let t2_5 : BitVec 1 := lut 0xEA80EA80956A956A t1_5 (y.extractLsb' 1 1) (x.extractLsb' 4 1) c1_1 0 0
  let c1_2 : BitVec 1 := lut 0xEA80EA80956A956A t1_5 (y.extractLsb' 1 1) (x.extractLsb' 4 1) c1_1 0 1
  -- row1_2
  let t2_6 : BitVec 1 := lut 0xEA80EA80956A956A t1_6 (y.extractLsb' 2 1) (x.extractLsb' 4 1) c1_2 0 0
  let t2_7 : BitVec 1 := lut 0xEA80EA80956A956A t1_6 (y.extractLsb' 2 1) (x.extractLsb' 4 1) c1_2 0 1
  let p_0 : BitVec 1 := t2_0
  let p_1 : BitVec 1 := t2_1
  let p_2 : BitVec 1 := t2_2
  let p_3 : BitVec 1 := t2_3
  let p_4 : BitVec 1 := t2_4
  let p_5 : BitVec 1 := t2_5
  let p_6 : BitVec 1 := t2_6
  let p_7 : BitVec 1 := t2_7
  p_7 ++ p_6 ++ p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 5) (y : BitVec 3) : mul53_uu x y = (x.zeroExtend 8) * (y.zeroExtend 8) := by
  unfold mul53_uu lut
  bv_decide

theorem mul53_uu_correct : ∀ (x : BitVec 5) (y : BitVec 3), mul53_uu x y = (x.zeroExtend 8) * (y.zeroExtend 8) := by
  decide +kernel
#print axioms mul53_uu_correct

def mul63_uu (x : BitVec 6) (y : BitVec 3) : BitVec 9 :=
  -- share
  let t0_0 : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let h : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- low
  let t0_1 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 0
  let t0_2 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 1
  -- bit3
  let t0_3 : BitVec 1 := lut 0x54B46CCC38F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- high
  let t0_4 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 0
  let t0_5 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 1
  let c0_0 : BitVec 1 := 0
  let t1_0 : BitVec 1 := t0_0
  let t1_1 : BitVec 1 := t0_1
  let t1_2 : BitVec 1 := t0_2
  -- row0_0
  let t1_3 : BitVec 1 := lut 0xEA80EA80956A956A t0_3 (y.extractLsb' 0 1) (x.extractLsb' 3 1) c0_0 0 0
  let c0_1 : BitVec 1 := lut 0xEA80EA80956A956A t0_3 (y.extractLsb' 0 1) (x.extractLsb' 3 1) c0_0 0 1
  -- row0_1
  let t1_4 : BitVec 1 := lut 0xEA80EA80956A956A t0_4 (y.extractLsb' 1 1) (x.extractLsb' 3 1) c0_1 0 0
  let c0_2 : BitVec 1 := lut 0xEA80EA80956A956A t0_4 (y.extractLsb' 1 1) (x.extractLsb' 3 1) c0_1 0 1
  -- row0_2
  let t1_5 : BitVec 1 := lut 0xEA80EA80956A956A t0_5 (y.extractLsb' 2 1) (x.extractLsb' 3 1) c0_2 0 0
  let t1_6 : BitVec 1 := lut 0xEA80EA80956A956A t0_5 (y.extractLsb' 2 1) (x.extractLsb' 3 1) c0_2 0 1
  let c1_0 : BitVec 1 := 0
  let t2_0 : BitVec 1 := t1_0
  let t2_1 : BitVec 1 := t1_1
  let t2_2 : BitVec 1 := t1_2
  let t2_3 : BitVec 1 := t1_3
  -- row1_0
  let t2_4 : BitVec 1 := lut 0xEA80EA80956A956A t1_4 (y.extractLsb' 0 1) (x.extractLsb' 4 1) c1_0 0 0
  let c1_1 : BitVec 1 := lut 0xEA80EA80956A956A t1_4 (y.extractLsb' 0 1) (x.extractLsb' 4 1) c1_0 0 1
  -- row1_1
  let t2_5 : BitVec 1 := lut 0xEA80EA80956A956A t1_5 (y.extractLsb' 1 1) (x.extractLsb' 4 1) c1_1 0 0
  let c1_2 : BitVec 1 := lut 0xEA80EA80956A956A t1_5 (y.extractLsb' 1 1) (x.extractLsb' 4 1) c1_1 0 1
  -- row1_2
  let t2_6 : BitVec 1 := lut 0xEA80EA80956A956A t1_6 (y.extractLsb' 2 1) (x.extractLsb' 4 1) c1_2 0 0
  let t2_7 : BitVec 1 := lut 0xEA80EA80956A956A t1_6 (y.extractLsb' 2 1) (x.extractLsb' 4 1) c1_2 0 1
  let c2_0 : BitVec 1 := 0
  let t3_0 : BitVec 1 := t2_0
  let t3_1 : BitVec 1 := t2_1
  let t3_2 : BitVec 1 := t2_2
  let t3_3 : BitVec 1 := t2_3
  let t3_4 : BitVec 1 := t2_4
  -- row2_0
  let t3_5 : BitVec 1 := lut 0xEA80EA80956A956A t2_5 (y.extractLsb' 0 1) (x.extractLsb' 5 1) c2_0 0 0
  let c2_1 : BitVec 1 := lut 0xEA80EA80956A956A t2_5 (y.extractLsb' 0 1) (x.extractLsb' 5 1) c2_0 0 1
  -- row2_1
  let t3_6 : BitVec 1 := lut 0xEA80EA80956A956A t2_6 (y.extractLsb' 1 1) (x.extractLsb' 5 1) c2_1 0 0
  let c2_2 : BitVec 1 := lut 0xEA80EA80956A956A t2_6 (y.extractLsb' 1 1) (x.extractLsb' 5 1) c2_1 0 1
  -- row2_2
  let t3_7 : BitVec 1 := lut 0xEA80EA80956A956A t2_7 (y.extractLsb' 2 1) (x.extractLsb' 5 1) c2_2 0 0
  let t3_8 : BitVec 1 := lut 0xEA80EA80956A956A t2_7 (y.extractLsb' 2 1) (x.extractLsb' 5 1) c2_2 0 1
  let p_0 : BitVec 1 := t3_0
  let p_1 : BitVec 1 := t3_1
  let p_2 : BitVec 1 := t3_2
  let p_3 : BitVec 1 := t3_3
  let p_4 : BitVec 1 := t3_4
  let p_5 : BitVec 1 := t3_5
  let p_6 : BitVec 1 := t3_6
  let p_7 : BitVec 1 := t3_7
  let p_8 : BitVec 1 := t3_8
  p_8 ++ p_7 ++ p_6 ++ p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 6) (y : BitVec 3) : mul63_uu x y = (x.zeroExtend 9) * (y.zeroExtend 9) := by
  unfold mul63_uu lut
  bv_decide

theorem mul63_uu_correct : ∀ (x : BitVec 6) (y : BitVec 3), mul63_uu x y = (x.zeroExtend 9) * (y.zeroExtend 9) := by
  decide +kernel
#print axioms mul63_uu_correct

def mul44_ss (x : BitVec 4) (y : BitVec 4) : BitVec 8 :=
  -- share
  let t0_0 : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let h : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- low
  let t0_1 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 0
  let t0_2 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 1
  -- bit3
  let t0_3 : BitVec 1 := lut 0x54B46CCC38F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- high
  let t0_4 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 0
  let t0_5 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 1
  let c0_0 : BitVec 1 := 0
  let t1_0 : BitVec 1 := t0_0
  let t1_1 : BitVec 1 := t0_1
  let t1_2 : BitVec 1 := t0_2
  -- row0_0
  let t1_3 : BitVec 1 := lut 0xD540D540956A956A t0_3 (y.extractLsb' 0 1) (x.extractLsb' 3 1) c0_0 0 0
  let c0_1 : BitVec 1 := lut 0xD540D540956A956A t0_3 (y.extractLsb' 0 1) (x.extractLsb' 3 1) c0_0 0 1
  -- row0_1
  let t1_4 : BitVec 1 := lut 0xD540D540956A956A t0_4 (y.extractLsb' 1 1) (x.extractLsb' 3 1) c0_1 0 0
  let c0_2 : BitVec 1 := lut 0xD540D540956A956A t0_4 (y.extractLsb' 1 1) (x.extractLsb' 3 1) c0_1 0 1
  -- row0_2
  let t1_5 : BitVec 1 := lut 0xD540D540956A956A t0_5 (y.extractLsb' 2 1) (x.extractLsb' 3 1) c0_2 0 0
  let t1_6 : BitVec 1 := lut 0xD540D540956A956A t0_5 (y.extractLsb' 2 1) (x.extractLsb' 3 1) c0_2 0 1
  let c1_0 : BitVec 1 := 0
  let t2_0 : BitVec 1 := t1_0
  let t2_1 : BitVec 1 := t1_1
  let t2_2 : BitVec 1 := t1_2
  -- row1_0
  let t2_3 : BitVec 1 := lut 0xD540D540956A956A t1_3 (x.extractLsb' 0 1) (y.extractLsb' 3 1) c1_0 0 0
  let c1_1 : BitVec 1 := lut 0xD540D540956A956A t1_3 (x.extractLsb' 0 1) (y.extractLsb' 3 1) c1_0 0 1
  -- row1_1
  let t2_4 : BitVec 1 := lut 0xD540D540956A956A t1_4 (x.extractLsb' 1 1) (y.extractLsb' 3 1) c1_1 0 0
  let c1_2 : BitVec 1 := lut 0xD540D540956A956A t1_4 (x.extractLsb' 1 1) (y.extractLsb' 3 1) c1_1 0 1
  -- row1_2
  let t2_5 : BitVec 1 := lut 0xD540D540956A956A t1_5 (x.extractLsb' 2 1) (y.extractLsb' 3 1) c1_2 0 0
  let c1_3 : BitVec 1 := lut 0xD540D540956A956A t1_5 (x.extractLsb' 2 1) (y.extractLsb' 3 1) c1_2 0 1
  -- row1_3
  let t2_6 : BitVec 1 := lut 0xBF2ABF2A956A956A t1_6 (x.extractLsb' 3 1) (y.extractLsb' 3 1) c1_3 0 0
  let t2_7 : BitVec 1 := lut 0xBF2ABF2A956A956A t1_6 (x.extractLsb' 3 1) (y.extractLsb' 3 1) c1_3 0 1
  let p_0 : BitVec 1 := t2_0
  let p_1 : BitVec 1 := t2_1
  let p_2 : BitVec 1 := t2_2
  let p_3 : BitVec 1 := t2_3
  let p_4 : BitVec 1 := t2_4
  let p_5 : BitVec 1 := t2_5
  let p_6 : BitVec 1 := t2_6
  let p_7 : BitVec 1 := t2_7
  p_7 ++ p_6 ++ p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 4) : mul44_ss x y = (x.signExtend 8) * (y.signExtend 8) := by
  unfold mul44_ss lut
  bv_decide

theorem mul44_ss_correct : ∀ (x : BitVec 4) (y : BitVec 4), mul44_ss x y = (x.signExtend 8) * (y.signExtend 8) := by
  decide +kernel
#print axioms mul44_ss_correct

end Products
