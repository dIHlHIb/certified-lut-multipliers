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

def mul33_uu (x : BitVec 3) (y : BitVec 3) : BitVec 6 :=
  -- share
  let p_0 : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let h : BitVec 1 := lut 0x00006EC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- low
  let p_1 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 0
  let p_2 : BitVec 1 := lut 0xB6FA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) h 1
  -- bit3
  let p_3 : BitVec 1 := lut 0x54B46CCC38F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- high
  let p_4 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 0
  let p_5 : BitVec 1 := lut 0x8000C8006C808400 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) h 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 3) (y : BitVec 3) : mul33_uu x y = (x.zeroExtend 6) * (y.zeroExtend 6) := by
  unfold mul33_uu lut
  bv_decide

theorem mul33_uu_correct : ∀ (x : BitVec 3) (y : BitVec 3), mul33_uu x y = (x.zeroExtend 6) * (y.zeroExtend 6) := by
  decide +kernel
#print axioms mul33_uu_correct

def mul33_us (x : BitVec 3) (y : BitVec 3) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E665AAAB4CCF000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0xFE1EC66638F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- high
  let p_4 : BitVec 1 := lut 0xFF00CE00F300C680 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0xFF00CE00F300C680 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 3) (y : BitVec 3) : mul33_us x y = (x.zeroExtend 6) * (y.signExtend 6) := by
  unfold mul33_us lut
  bv_decide

theorem mul33_us_correct : ∀ (x : BitVec 3) (y : BitVec 3), mul33_us x y = (x.zeroExtend 6) * (y.signExtend 6) := by
  decide +kernel
#print axioms mul33_us_correct

def mul33_su (x : BitVec 3) (y : BitVec 3) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E665AAAB4CCF000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0xA4B49CCCC8F0F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- high
  let p_4 : BitVec 1 := lut 0xCCCCCC4088CCAC40 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0xCCCCCC4088CCAC40 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 3) (y : BitVec 3) : mul33_su x y = (x.signExtend 6) * (y.zeroExtend 6) := by
  unfold mul33_su lut
  bv_decide

theorem mul33_su_correct : ∀ (x : BitVec 3) (y : BitVec 3), mul33_su x y = (x.signExtend 6) * (y.zeroExtend 6) := by
  decide +kernel
#print axioms mul33_su_correct

def mul33_ss (x : BitVec 3) (y : BitVec 3) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E665AAAB4CCF000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0x0E1E3666C8F0F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- high
  let p_4 : BitVec 1 := lut 0x33CC024033CC0640 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0x33CC024033CC0640 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 3) (y : BitVec 3) : mul33_ss x y = (x.signExtend 6) * (y.signExtend 6) := by
  unfold mul33_ss lut
  bv_decide

theorem mul33_ss_correct : ∀ (x : BitVec 3) (y : BitVec 3), mul33_ss x y = (x.signExtend 6) * (y.signExtend 6) := by
  decide +kernel
#print axioms mul33_ss_correct

def mul42_uu (x : BitVec 4) (y : BitVec 2) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0xB4B4CCCCF0F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0xC738F0F0FF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- high
  let p_4 : BitVec 1 := lut 0x8000C00048002400 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_3 0
  let p_5 : BitVec 1 := lut 0x8000C00048002400 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 2) : mul42_uu x y = (x.zeroExtend 6) * (y.zeroExtend 6) := by
  unfold mul42_uu lut
  bv_decide

theorem mul42_uu_correct : ∀ (x : BitVec 4) (y : BitVec 2), mul42_uu x y = (x.zeroExtend 6) * (y.zeroExtend 6) := by
  decide +kernel
#print axioms mul42_uu_correct

def mul42_us (x : BitVec 4) (y : BitVec 2) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E1E6666F0F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0x01FE1E1EFF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- high
  let p_4 : BitVec 1 := lut 0x7F00CE007300C600 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_3 0
  let p_5 : BitVec 1 := lut 0x7F00CE007300C600 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 2) : mul42_us x y = (x.zeroExtend 6) * (y.signExtend 6) := by
  unfold mul42_us lut
  bv_decide

theorem mul42_us_correct : ∀ (x : BitVec 4) (y : BitVec 2), mul42_us x y = (x.zeroExtend 6) * (y.signExtend 6) := by
  decide +kernel
#print axioms mul42_us_correct

def mul42_su (x : BitVec 4) (y : BitVec 2) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0xB4B4CCCCF0F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0xC738F0F0FF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- high
  let p_4 : BitVec 1 := lut 0xC8C0C40088C0E400 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_3 0
  let p_5 : BitVec 1 := lut 0xC8C0C40088C0E400 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 2) : mul42_su x y = (x.signExtend 6) * (y.zeroExtend 6) := by
  unfold mul42_su lut
  bv_decide

theorem mul42_su_correct : ∀ (x : BitVec 4) (y : BitVec 2), mul42_su x y = (x.signExtend 6) * (y.zeroExtend 6) := by
  decide +kernel
#print axioms mul42_su_correct

def mul42_ss (x : BitVec 4) (y : BitVec 2) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E1E6666F0F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0x01FE1E1EFF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- high
  let p_4 : BitVec 1 := lut 0x33C0020033C00600 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_3 0
  let p_5 : BitVec 1 := lut 0x33C0020033C00600 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 2) : mul42_ss x y = (x.signExtend 6) * (y.signExtend 6) := by
  unfold mul42_ss lut
  bv_decide

theorem mul42_ss_correct : ∀ (x : BitVec 4) (y : BitVec 2), mul42_ss x y = (x.signExtend 6) * (y.signExtend 6) := by
  decide +kernel
#print axioms mul42_ss_correct

def direct33_uu (x : BitVec 3) (y : BitVec 3) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E665AAAB4CCF000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0x54B46CCC38F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit4
  let p_4 : BitVec 1 := lut 0x983870F0C0000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit5
  let p_5 : BitVec 1 := lut 0xE0C0800000000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 3) (y : BitVec 3) : direct33_uu x y = (x.zeroExtend 6) * (y.zeroExtend 6) := by
  unfold direct33_uu lut
  bv_decide

theorem direct33_uu_correct : ∀ (x : BitVec 3) (y : BitVec 3), direct33_uu x y = (x.zeroExtend 6) * (y.zeroExtend 6) := by
  decide +kernel
#print axioms direct33_uu_correct

def direct33_us (x : BitVec 3) (y : BitVec 3) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E665AAAB4CCF000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0xFE1EC66638F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit4
  let p_4 : BitVec 1 := lut 0xFEFE3E1EC0000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit5
  let p_5 : BitVec 1 := lut 0xFEFEFEFE00000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 3) (y : BitVec 3) : direct33_us x y = (x.zeroExtend 6) * (y.signExtend 6) := by
  unfold direct33_us lut
  bv_decide

theorem direct33_us_correct : ∀ (x : BitVec 3) (y : BitVec 3), direct33_us x y = (x.zeroExtend 6) * (y.signExtend 6) := by
  decide +kernel
#print axioms direct33_us_correct

def direct33_su (x : BitVec 3) (y : BitVec 3) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E665AAAB4CCF000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0xA4B49CCCC8F0F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit4
  let p_4 : BitVec 1 := lut 0xC8C8E0F0F0F0F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit5
  let p_5 : BitVec 1 := lut 0xF0F0F0F0F0F0F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 3) (y : BitVec 3) : direct33_su x y = (x.signExtend 6) * (y.zeroExtend 6) := by
  unfold direct33_su lut
  bv_decide

theorem direct33_su_correct : ∀ (x : BitVec 3) (y : BitVec 3), direct33_su x y = (x.signExtend 6) * (y.zeroExtend 6) := by
  decide +kernel
#print axioms direct33_su_correct

def direct33_ss (x : BitVec 3) (y : BitVec 3) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E665AAAB4CCF000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0x0E1E3666C8F0F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit4
  let p_4 : BitVec 1 := lut 0x0E0E0E1EF0F0F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  -- bit5
  let p_5 : BitVec 1 := lut 0x0E0E0E0EF0F0F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1)
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 3) (y : BitVec 3) : direct33_ss x y = (x.signExtend 6) * (y.signExtend 6) := by
  unfold direct33_ss lut
  bv_decide

theorem direct33_ss_correct : ∀ (x : BitVec 3) (y : BitVec 3), direct33_ss x y = (x.signExtend 6) * (y.signExtend 6) := by
  decide +kernel
#print axioms direct33_ss_correct

def direct42_uu (x : BitVec 4) (y : BitVec 2) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0xB4B4CCCCF0F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0xC738F0F0FF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit4
  let p_4 : BitVec 1 := lut 0x07C0FF0000000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit5
  let p_5 : BitVec 1 := lut 0xF800000000000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 2) : direct42_uu x y = (x.zeroExtend 6) * (y.zeroExtend 6) := by
  unfold direct42_uu lut
  bv_decide

theorem direct42_uu_correct : ∀ (x : BitVec 4) (y : BitVec 2), direct42_uu x y = (x.zeroExtend 6) * (y.zeroExtend 6) := by
  decide +kernel
#print axioms direct42_uu_correct

def direct42_us (x : BitVec 4) (y : BitVec 2) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E1E6666F0F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0x01FE1E1EFF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit4
  let p_4 : BitVec 1 := lut 0xFFFE01FE00000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit5
  let p_5 : BitVec 1 := lut 0xFFFEFFFE00000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 2) : direct42_us x y = (x.zeroExtend 6) * (y.signExtend 6) := by
  unfold direct42_us lut
  bv_decide

theorem direct42_us_correct : ∀ (x : BitVec 4) (y : BitVec 2), direct42_us x y = (x.zeroExtend 6) * (y.signExtend 6) := by
  decide +kernel
#print axioms direct42_us_correct

def direct42_su (x : BitVec 4) (y : BitVec 2) : BitVec 6 :=
  -- outer
  let p_0 : BitVec 1 := lut 0x0000CCC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_5 : BitVec 1 := lut 0x0000CCC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- low
  let p_1 : BitVec 1 := lut 0xB4CCF00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0
  let p_2 : BitVec 1 := lut 0xB4CCF00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 1
  -- bit3
  let p_3 : BitVec 1 := lut 0xC738F0F0FF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit4
  let p_4 : BitVec 1 := lut 0xF8C0FF00FF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 2) : direct42_su x y = (x.signExtend 6) * (y.zeroExtend 6) := by
  unfold direct42_su lut
  bv_decide

theorem direct42_su_correct : ∀ (x : BitVec 4) (y : BitVec 2), direct42_su x y = (x.signExtend 6) * (y.zeroExtend 6) := by
  decide +kernel
#print axioms direct42_su_correct

def direct42_ss (x : BitVec 4) (y : BitVec 2) : BitVec 6 :=
  -- low
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- bit2
  let p_2 : BitVec 1 := lut 0x1E1E6666F0F00000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit3
  let p_3 : BitVec 1 := lut 0x01FE1E1EFF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit4
  let p_4 : BitVec 1 := lut 0x00FE01FEFF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  -- bit5
  let p_5 : BitVec 1 := lut 0x00FE00FEFF000000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1)
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 2) : direct42_ss x y = (x.signExtend 6) * (y.signExtend 6) := by
  unfold direct42_ss lut
  bv_decide

theorem direct42_ss_correct : ∀ (x : BitVec 4) (y : BitVec 2), direct42_ss x y = (x.signExtend 6) * (y.signExtend 6) := by
  decide +kernel
#print axioms direct42_ss_correct

end Products
