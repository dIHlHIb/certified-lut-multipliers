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

def tile_11867 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let p_2 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- pair1
  let p_1 : BitVec 1 := lut 0x800068C0A0A0A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_2 0
  let p_4 : BitVec 1 := lut 0x800068C0A0A0A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_2 1
  -- pair2
  let p_3 : BitVec 1 := lut 0x800080006AC0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 0
  let p_5 : BitVec 1 := lut 0x800080006AC0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1011/1011/1000 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_11867 x y).zeroExtend 8 = selected 0b1101 0b1101 0b0001 x y := by
  unfold tile_11867 lut selected
  bv_decide

theorem tile_11867_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_11867 x y).zeroExtend 8 = selected 0b1101 0b1101 0b0001 x y := by
  decide +kernel
#print axioms tile_11867_correct

def tile_11872 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let p_2 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- pair1
  let p_1 : BitVec 1 := lut 0xC0000000AA00AA00 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0
  let p_5 : BitVec 1 := lut 0xC0000000AA00AA00 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 1
  -- pair2
  let p_3 : BitVec 1 := lut 0x4C006C806AC0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 0
  let p_4 : BitVec 1 := lut 0x4C006C806AC0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1111/0011/1000 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_11872 x y).zeroExtend 8 = selected 0b1111 0b1100 0b0001 x y := by
  unfold tile_11872 lut selected
  bv_decide

theorem tile_11872_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_11872 x y).zeroExtend 8 = selected 0b1111 0b1100 0b0001 x y := by
  decide +kernel
#print axioms tile_11872_correct

def tile_15576 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x70F000007800F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0
  let p_3 : BitVec 1 := lut 0x70F000007800F000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0x8000A0802080CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0x8000A0802080CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1110/1011/0010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_15576 x y).zeroExtend 8 = selected 0b0111 0b1101 0b0100 x y := by
  unfold tile_15576 lut selected
  bv_decide

theorem tile_15576_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_15576 x y).zeroExtend 8 = selected 0b0111 0b1101 0b0100 x y := by
  decide +kernel
#print axioms tile_15576_correct

def tile_15610 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x78F0000044CC0000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0
  let p_3 : BitVec 1 := lut 0x78F0000044CC0000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0x8000A08060C0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0x8000A08060C0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1100/1111/0010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_15610 x y).zeroExtend 8 = selected 0b0011 0b1111 0b0100 x y := by
  unfold tile_15610 lut selected
  bv_decide

theorem tile_15610_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_15610 x y).zeroExtend 8 = selected 0b0011 0b1111 0b0100 x y := by
  decide +kernel
#print axioms tile_15610_correct

def tile_15624 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0xC0C060C0AA000AA0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 0
  let p_3 : BitVec 1 := lut 0xC0C060C0AA000AA0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 1
  -- pair2
  let p_4 : BitVec 1 := lut 0x8000A0006080CA40 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0x8000A0006080CA40 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1100/1011/1010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_15624 x y).zeroExtend 8 = selected 0b0011 0b1101 0b0101 x y := by
  unfold tile_15624 lut selected
  bv_decide

theorem tile_15624_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_15624 x y).zeroExtend 8 = selected 0b0011 0b1101 0b0101 x y := by
  decide +kernel
#print axioms tile_15624_correct

def tile_16790 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x2AAA80006AC06AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 0
  let p_3 : BitVec 1 := lut 0x2AAA80006AC06AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0xA0008000CAC06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 0
  let p_5 : BitVec 1 := lut 0xA0008000CAC06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1110/0101/0110 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_16790 x y).zeroExtend 8 = selected 0b0111 0b1010 0b0110 x y := by
  unfold tile_16790 lut selected
  bv_decide

theorem tile_16790_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_16790 x y).zeroExtend 8 = selected 0b0111 0b1010 0b0110 x y := by
  decide +kernel
#print axioms tile_16790_correct

def tile_16795 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x00004C0000006AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_3 : BitVec 1 := lut 0x00004C0000006AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair2
  let p_4 : BitVec 1 := lut 0xA0808000CA606AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 0
  let p_5 : BitVec 1 := lut 0xA0808000CA606AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1110/0111/0010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_16795 x y).zeroExtend 8 = selected 0b0111 0b1110 0b0100 x y := by
  unfold tile_16795 lut selected
  bv_decide

theorem tile_16795_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_16795 x y).zeroExtend 8 = selected 0b0111 0b1110 0b0100 x y := by
  decide +kernel
#print axioms tile_16795_correct

def tile_16798 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x4C80CC006A6AC0C0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 0
  let p_3 : BitVec 1 := lut 0x4C80CC006A6AC0C0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0xA0008000CAC06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 0
  let p_5 : BitVec 1 := lut 0xA0008000CAC06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1010/1011/1010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_16798 x y).zeroExtend 8 = selected 0b0101 0b1101 0b0101 x y := by
  unfold tile_16798 lut selected
  bv_decide

theorem tile_16798_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_16798 x y).zeroExtend 8 = selected 0b0101 0b1101 0b0101 x y := by
  decide +kernel
#print axioms tile_16798_correct

def tile_16803 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x00004C0000006AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_3 : BitVec 1 := lut 0x00004C0000006AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair2
  let p_4 : BitVec 1 := lut 0x8000A0802080CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0x8000A0802080CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1010/1111/0010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_16803 x y).zeroExtend 8 = selected 0b0101 0b1111 0b0100 x y := by
  unfold tile_16803 lut selected
  bv_decide

theorem tile_16803_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_16803 x y).zeroExtend 8 = selected 0b0101 0b1111 0b0100 x y := by
  decide +kernel
#print axioms tile_16803_correct

def tile_16809 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x4C80CC006A6AC0C0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 0
  let p_3 : BitVec 1 := lut 0x4C80CC006A6AC0C0 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0xA0008000CAC06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 0
  let p_5 : BitVec 1 := lut 0xA0008000CAC06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1110/0011/1010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_16809 x y).zeroExtend 8 = selected 0b0111 0b1100 0b0101 x y := by
  unfold tile_16809 lut selected
  bv_decide

theorem tile_16809_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_16809 x y).zeroExtend 8 = selected 0b0111 0b1100 0b0101 x y := by
  decide +kernel
#print axioms tile_16809_correct

def tile_16810 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0
  let p_3 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0x80808000EA406AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 0
  let p_5 : BitVec 1 := lut 0x80808000EA406AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1111/0101/0010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_16810 x y).zeroExtend 8 = selected 0b1111 0b1010 0b0100 x y := by
  unfold tile_16810 lut selected
  bv_decide

theorem tile_16810_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_16810 x y).zeroExtend 8 = selected 0b1111 0b1010 0b0100 x y := by
  decide +kernel
#print axioms tile_16810_correct

def tile_16831 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 0
  let p_3 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0x8000A0006080CA40 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0x8000A0006080CA40 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1000/1111/1010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_16831 x y).zeroExtend 8 = selected 0b0001 0b1111 0b0101 x y := by
  unfold tile_16831 lut selected
  bv_decide

theorem tile_16831_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_16831 x y).zeroExtend 8 = selected 0b0001 0b1111 0b0101 x y := by
  decide +kernel
#print axioms tile_16831_correct

def tile_16843 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 0
  let p_3 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0x8000A0006080CA40 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0x8000A0006080CA40 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1100/0111/1010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_16843 x y).zeroExtend 8 = selected 0b0011 0b1110 0b0101 x y := by
  unfold tile_16843 lut selected
  bv_decide

theorem tile_16843_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_16843 x y).zeroExtend 8 = selected 0b0011 0b1110 0b0101 x y := by
  decide +kernel
#print axioms tile_16843_correct

def tile_19139 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x5AAAF000CC00CC00 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0
  let p_3 : BitVec 1 := lut 0x5AAAF000CC00CC00 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 0
  let p_5 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1111/0001/0110 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_19139 x y).zeroExtend 8 = selected 0b1111 0b1000 0b0110 x y := by
  unfold tile_19139 lut selected
  bv_decide

theorem tile_19139_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_19139 x y).zeroExtend 8 = selected 0b1111 0b1000 0b0110 x y := by
  decide +kernel
#print axioms tile_19139_correct

def tile_19177 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x3CCCF000AAAA0000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0
  let p_3 : BitVec 1 := lut 0x3CCCF000AAAA0000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 0
  let p_5 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1101/0001/1110 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_19177 x y).zeroExtend 8 = selected 0b1011 0b1000 0b0111 x y := by
  unfold tile_19177 lut selected
  bv_decide

theorem tile_19177_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_19177 x y).zeroExtend 8 = selected 0b1011 0b1000 0b0111 x y := by
  decide +kernel
#print axioms tile_19177_correct

def tile_19186 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x6A6AC0C0AA00AA00 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 0
  let p_3 : BitVec 1 := lut 0x6A6AC0C0AA00AA00 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 0
  let p_5 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1101/0101/0110 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_19186 x y).zeroExtend 8 = selected 0b1011 0b1010 0b0110 x y := by
  unfold tile_19186 lut selected
  bv_decide

theorem tile_19186_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_19186 x y).zeroExtend 8 = selected 0b1011 0b1010 0b0110 x y := by
  decide +kernel
#print axioms tile_19186_correct

def tile_20297 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x0000CC000000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let p_5 : BitVec 1 := lut 0x0000CC000000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- pair1
  let p_1 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0
  let p_2 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 1
  -- pair2
  let p_3 : BitVec 1 := lut 0x80808000EA406AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 0
  let p_4 : BitVec 1 := lut 0x80808000EA406AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1110/1010/0101 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_20297 x y).zeroExtend 8 = selected 0b0111 0b0101 0b1010 x y := by
  unfold tile_20297 lut selected
  bv_decide

theorem tile_20297_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_20297 x y).zeroExtend 8 = selected 0b0111 0b0101 0b1010 x y := by
  decide +kernel
#print axioms tile_20297_correct

def tile_20325 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x0000CC000000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let p_5 : BitVec 1 := lut 0x0000CC000000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- pair1
  let p_1 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0
  let p_2 : BitVec 1 := lut 0x7800F00066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 1
  -- pair2
  let p_3 : BitVec 1 := lut 0x8000A0006080CA40 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 0
  let p_4 : BitVec 1 := lut 0x8000A0006080CA40 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1111/1010/0001 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_20325 x y).zeroExtend 8 = selected 0b1111 0b0101 0b1000 x y := by
  unfold tile_20325 lut selected
  bv_decide

theorem tile_20325_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_20325 x y).zeroExtend 8 = selected 0b1111 0b0101 0b1000 x y := by
  decide +kernel
#print axioms tile_20325_correct

def tile_20342 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0xCC00CC000000A0A0 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 0
  let p_5 : BitVec 1 := lut 0xCC00CC000000A0A0 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 1
  -- pair2
  let p_3 : BitVec 1 := lut 0xA0808000CA606AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 0
  let p_4 : BitVec 1 := lut 0xA0808000CA606AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1100/1110/0101 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_20342 x y).zeroExtend 8 = selected 0b0011 0b0111 0b1010 x y := by
  unfold tile_20342 lut selected
  bv_decide

theorem tile_20342_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_20342 x y).zeroExtend 8 = selected 0b0011 0b0111 0b1010 x y := by
  decide +kernel
#print axioms tile_20342_correct

def tile_20343 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x4C00A000AA000AA0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 0
  let p_4 : BitVec 1 := lut 0x4C00A000AA000AA0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 1
  -- pair2
  let p_3 : BitVec 1 := lut 0xCC00CC006AC0CAC0 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) p_1 0
  let p_5 : BitVec 1 := lut 0xCC00CC006AC0CAC0 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1101/1000/1101 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_20343 x y).zeroExtend 8 = selected 0b1011 0b0001 0b1011 x y := by
  unfold tile_20343 lut selected
  bv_decide

theorem tile_20343_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_20343 x y).zeroExtend 8 = selected 0b1011 0b0001 0b1011 x y := by
  decide +kernel
#print axioms tile_20343_correct

def tile_20350 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0xCC00CC000000A0A0 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 0
  let p_5 : BitVec 1 := lut 0xCC00CC000000A0A0 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 1
  -- pair2
  let p_3 : BitVec 1 := lut 0x8000A0806AC0CA60 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) p_1 0
  let p_4 : BitVec 1 := lut 0x8000A0806AC0CA60 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1101/1100/0101 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_20350 x y).zeroExtend 8 = selected 0b1011 0b0011 0b1010 x y := by
  unfold tile_20350 lut selected
  bv_decide

theorem tile_20350_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_20350 x y).zeroExtend 8 = selected 0b1011 0b0011 0b1010 x y := by
  decide +kernel
#print axioms tile_20350_correct

def tile_20351 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0xCC00CC00AA000AA0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 0
  let p_5 : BitVec 1 := lut 0xCC00CC00AA000AA0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_1 1
  -- pair2
  let p_3 : BitVec 1 := lut 0xA0008000CAC06AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 0
  let p_4 : BitVec 1 := lut 0xA0008000CAC06AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1100/1010/1101 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_20351 x y).zeroExtend 8 = selected 0b0011 0b0101 0b1011 x y := by
  unfold tile_20351 lut selected
  bv_decide

theorem tile_20351_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_20351 x y).zeroExtend 8 = selected 0b0011 0b0101 0b1011 x y := by
  decide +kernel
#print axioms tile_20351_correct

def tile_21216 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0
  let p_5 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_3 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 0
  let p_4 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1010/1010/1101 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_21216 x y).zeroExtend 8 = selected 0b0101 0b0101 0b1011 x y := by
  unfold tile_21216 lut selected
  bv_decide

theorem tile_21216_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_21216 x y).zeroExtend 8 = selected 0b0101 0b0101 0b1011 x y := by
  decide +kernel
#print axioms tile_21216_correct

def tile_21225 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0
  let p_5 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_3 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 0
  let p_4 : BitVec 1 := lut 0xC8008000A6C06AC0 (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_0 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1110/0010/1101 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_21225 x y).zeroExtend 8 = selected 0b0111 0b0100 0b1011 x y := by
  unfold tile_21225 lut selected
  bv_decide

theorem tile_21225_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_21225 x y).zeroExtend 8 = selected 0b0111 0b0100 0b1011 x y := by
  decide +kernel
#print axioms tile_21225_correct

def tile_21240 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0
  let p_5 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_3 : BitVec 1 := lut 0x8000A0806AC0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 0
  let p_4 : BitVec 1 := lut 0x8000A0806AC0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1011/1010/1001 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_21240 x y).zeroExtend 8 = selected 0b1101 0b0101 0b1001 x y := by
  unfold tile_21240 lut selected
  bv_decide

theorem tile_21240_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_21240 x y).zeroExtend 8 = selected 0b1101 0b0101 0b1001 x y := by
  decide +kernel
#print axioms tile_21240_correct

def tile_21247 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000C0000000A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0
  let p_5 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_3 : BitVec 1 := lut 0x8000A0806AC0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 0
  let p_4 : BitVec 1 := lut 0x8000A0806AC0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) p_2 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1111/0010/1001 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_21247 x y).zeroExtend 8 = selected 0b1111 0b0100 0b1001 x y := by
  unfold tile_21247 lut selected
  bv_decide

theorem tile_21247_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_21247 x y).zeroExtend 8 = selected 0b1111 0b0100 0b1001 x y := by
  decide +kernel
#print axioms tile_21247_correct

def tile_21271 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 0
  let p_1 : BitVec 1 := lut 0x000000A000000088 (x.extractLsb' 0 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 0
  let p_5 : BitVec 1 := lut 0xF0F0000066AACC00 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_3 : BitVec 1 := lut 0xAA008000C0C06AC0 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) p_1 0
  let p_4 : BitVec 1 := lut 0xAA008000C0C06AC0 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1001/1100/1101 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_21271 x y).zeroExtend 8 = selected 0b1001 0b0011 0b1011 x y := by
  unfold tile_21271 lut selected
  bv_decide

theorem tile_21271_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_21271 x y).zeroExtend 8 = selected 0b1001 0b0011 0b1011 x y := by
  decide +kernel
#print axioms tile_21271_correct

def tile_21860 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 0
  let p_1 : BitVec 1 := lut 0x00006AC00000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0 1
  -- pair1
  let p_2 : BitVec 1 := lut 0x38F00000B4CCF000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 0
  let p_3 : BitVec 1 := lut 0x38F00000B4CCF000 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (x.extractLsb' 2 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) 1
  -- pair2
  let p_4 : BitVec 1 := lut 0x8000A08060C0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 0
  let p_5 : BitVec 1 := lut 0x8000A08060C0CA60 (x.extractLsb' 2 1) (x.extractLsb' 3 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) p_3 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1110/1111/0010 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_21860 x y).zeroExtend 8 = selected 0b0111 0b1111 0b0100 x y := by
  unfold tile_21860 lut selected
  bv_decide

theorem tile_21860_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_21860 x y).zeroExtend 8 = selected 0b0111 0b1111 0b0100 x y := by
  decide +kernel
#print axioms tile_21860_correct

def tile_24389 (x : BitVec 4) (y : BitVec 3) : BitVec 6 :=
  -- pair0
  let p_0 : BitVec 1 := lut 0x0000CC000000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 0
  let p_5 : BitVec 1 := lut 0x0000CC000000A0A0 (x.extractLsb' 0 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) 0 1
  -- pair1
  let p_1 : BitVec 1 := lut 0xE6AA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 0
  let p_2 : BitVec 1 := lut 0xE6AA4C006AC06AC0 (x.extractLsb' 0 1) (x.extractLsb' 1 1) (y.extractLsb' 0 1) (y.extractLsb' 1 1) (y.extractLsb' 2 1) 1
  -- pair2
  let p_3 : BitVec 1 := lut 0x8A00A08060C0CA60 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) p_1 0
  let p_4 : BitVec 1 := lut 0x8A00A08060C0CA60 (x.extractLsb' 1 1) (x.extractLsb' 3 1) (y.extractLsb' 0 1) (y.extractLsb' 2 1) p_1 1
  p_5 ++ p_4 ++ p_3 ++ p_2 ++ p_1 ++ p_0

-- 1101/1100/1101 in tiles.tsv, low x bit first in each row
-- Separate SAT replay. The named theorem below is entirely kernel checked.
example (x : BitVec 4) (y : BitVec 3) : (tile_24389 x y).zeroExtend 8 = selected 0b1011 0b0011 0b1011 x y := by
  unfold tile_24389 lut selected
  bv_decide

theorem tile_24389_correct : ∀ (x : BitVec 4) (y : BitVec 3), (tile_24389 x y).zeroExtend 8 = selected 0b1011 0b0011 0b1011 x y := by
  decide +kernel
#print axioms tile_24389_correct

end Products
