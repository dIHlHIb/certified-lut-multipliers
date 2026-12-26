import Model

/-! Three sites are necessary and sufficient for each selected tile.
Generated witnesses by dIHlHIb. AI-assisted work without human review.
Each short test list separates the six target bits and all input wires.
Each upper bound reduces definitionally to the corresponding circuit in Tiles. -/
namespace Products.Sites
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem tile_11867_minimum : MinimumThree 0b1101 0b1101 0b0001 2 := by
  constructor
  · refine ⟨[⟨0x800080006AC0CA60, 4, 5, 6, 7, 10, 1⟩,
     ⟨0x800068C0A0A0A0A0, 2, 5, 7, 8, 10, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 4, 6, 8, 0, 1⟩],
      ⟨9, 11, 10, 13, 12, 14⟩, ?_, rfl, rfl⟩
    exact tile_11867_correct
  · have sep : Distinct 0b1101 0b1101 0b0001 [(1, 7), (6, 3), (11, 2), (9, 1), (12, 3)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_11867_minimum

theorem tile_11872_minimum : MinimumThree 0b1111 0b1100 0b0001 2 := by
  constructor
  · refine ⟨[⟨0x4C006C806AC0CA60, 4, 5, 6, 7, 10, 1⟩,
     ⟨0xC0000000AA00AA00, 3, 4, 5, 6, 7, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 4, 6, 8, 0, 1⟩],
      ⟨9, 11, 10, 13, 14, 12⟩, ?_, rfl, rfl⟩
    exact tile_11872_correct
  · have sep : Distinct 0b1111 0b1100 0b0001 [(1, 7), (6, 3), (12, 6), (15, 4), (12, 3)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_11872_minimum

theorem tile_15576_minimum : MinimumThree 0b0111 0b1101 0b0100 2 := by
  constructor
  · refine ⟨[⟨0x8000A0802080CA60, 4, 5, 7, 8, 12, 1⟩,
     ⟨0x70F000007800F000, 2, 3, 4, 6, 7, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 3, 6, 7, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_15576_correct
  · have sep : Distinct 0b0111 0b1101 0b0100 [(1, 7), (4, 7), (14, 1), (7, 2), (7, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_15576_minimum

theorem tile_15610_minimum : MinimumThree 0b0011 0b1111 0b0100 2 := by
  constructor
  · refine ⟨[⟨0x8000A08060C0CA60, 4, 5, 7, 8, 12, 1⟩,
     ⟨0x78F0000044CC0000, 2, 3, 4, 6, 7, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 3, 6, 7, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_15610_correct
  · have sep : Distinct 0b0011 0b1111 0b0100 [(1, 7), (6, 3), (10, 6), (7, 4), (7, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_15610_minimum

theorem tile_15624_minimum : MinimumThree 0b0011 0b1101 0b0101 3 := by
  constructor
  · refine ⟨[⟨0x8000A0006080CA40, 4, 5, 7, 8, 12, 1⟩,
     ⟨0xC0C060C0AA000AA0, 2, 4, 7, 8, 10, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 3, 6, 7, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_15624_correct
  · have sep : Distinct 0b0011 0b1101 0b0101 [(1, 7), (4, 7), (11, 2), (7, 4), (7, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_15624_minimum

theorem tile_16790_minimum : MinimumThree 0b0111 0b1010 0b0110 2 := by
  constructor
  · refine ⟨[⟨0xA0008000CAC06AC0, 4, 5, 7, 8, 10, 1⟩,
     ⟨0x2AAA80006AC06AC0, 3, 4, 6, 7, 8, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_16790_correct
  · have sep : Distinct 0b0111 0b1010 0b0110 [(2, 7), (5, 3), (9, 6), (11, 1), (14, 6)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_16790_minimum

theorem tile_16795_minimum : MinimumThree 0b0111 0b1110 0b0100 2 := by
  constructor
  · refine ⟨[⟨0xA0808000CA606AC0, 4, 5, 7, 8, 10, 1⟩,
     ⟨0x00004C0000006AC0, 3, 4, 6, 7, 0, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_16795_correct
  · have sep : Distinct 0b0111 0b1110 0b0100 [(2, 7), (5, 3), (12, 6), (15, 4), (0, 1)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_16795_minimum

theorem tile_16798_minimum : MinimumThree 0b0101 0b1101 0b0101 2 := by
  constructor
  · refine ⟨[⟨0xA0008000CAC06AC0, 4, 5, 7, 8, 9, 1⟩,
     ⟨0x4C80CC006A6AC0C0, 2, 4, 6, 7, 8, 1⟩,
     ⟨0x000000A000000088, 2, 6, 7, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_16798_correct
  · have sep : Distinct 0b0101 0b1101 0b0101 [(1, 7), (6, 3), (11, 2), (5, 4), (5, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_16798_minimum

theorem tile_16803_minimum : MinimumThree 0b0101 0b1111 0b0100 2 := by
  constructor
  · refine ⟨[⟨0x8000A0802080CA60, 4, 5, 7, 8, 12, 1⟩,
     ⟨0x00004C0000006AC0, 3, 4, 6, 7, 0, 1⟩,
     ⟨0x000000A000000088, 2, 6, 7, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_16803_correct
  · have sep : Distinct 0b0101 0b1111 0b0100 [(1, 7), (4, 7), (11, 2), (7, 1), (6, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_16803_minimum

theorem tile_16809_minimum : MinimumThree 0b0111 0b1100 0b0101 2 := by
  constructor
  · refine ⟨[⟨0xA0008000CAC06AC0, 4, 5, 7, 8, 9, 1⟩,
     ⟨0x4C80CC006A6AC0C0, 2, 4, 6, 7, 8, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_16809_correct
  · have sep : Distinct 0b0111 0b1100 0b0101 [(1, 7), (6, 3), (12, 6), (15, 4)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_16809_minimum

theorem tile_16810_minimum : MinimumThree 0b1111 0b1010 0b0100 2 := by
  constructor
  · refine ⟨[⟨0x80808000EA406AC0, 4, 5, 7, 8, 10, 1⟩,
     ⟨0x7800F00066AACC00, 3, 4, 5, 6, 7, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_16810_correct
  · have sep : Distinct 0b1111 0b1010 0b0100 [(2, 7), (5, 5), (11, 1), (11, 2), (12, 6)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_16810_minimum

theorem tile_16831_minimum : MinimumThree 0b0001 0b1111 0b0101 2 := by
  constructor
  · refine ⟨[⟨0x8000A0006080CA40, 4, 5, 7, 8, 12, 1⟩,
     ⟨0x7800F00066AACC00, 2, 3, 4, 7, 8, 1⟩,
     ⟨0x000000A000000088, 2, 6, 7, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_16831_correct
  · have sep : Distinct 0b0001 0b1111 0b0101 [(1, 7), (4, 7), (15, 1), (7, 4), (7, 6)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_16831_minimum

theorem tile_16843_minimum : MinimumThree 0b0011 0b1110 0b0101 2 := by
  constructor
  · refine ⟨[⟨0x8000A0006080CA40, 4, 5, 7, 8, 12, 1⟩,
     ⟨0x7800F00066AACC00, 2, 3, 4, 7, 8, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_16843_correct
  · have sep : Distinct 0b0011 0b1110 0b0101 [(1, 7), (6, 3), (11, 6), (10, 5), (7, 6)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_16843_minimum

theorem tile_19139_minimum : MinimumThree 0b1111 0b1000 0b0110 2 := by
  constructor
  · refine ⟨[⟨0xC8008000A6C06AC0, 4, 5, 7, 8, 10, 1⟩,
     ⟨0x5AAAF000CC00CC00, 3, 4, 5, 6, 8, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_19139_correct
  · have sep : Distinct 0b1111 0b1000 0b0110 [(2, 7), (5, 3), (12, 5), (13, 6), (2, 0)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_19139_minimum

theorem tile_19177_minimum : MinimumThree 0b1011 0b1000 0b0111 2 := by
  constructor
  · refine ⟨[⟨0xC8008000A6C06AC0, 4, 5, 7, 8, 10, 1⟩,
     ⟨0x3CCCF000AAAA0000, 2, 3, 5, 6, 8, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_19177_correct
  · have sep : Distinct 0b1011 0b1000 0b0111 [(1, 7), (6, 6), (10, 1), (7, 3), (13, 6)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_19177_minimum

theorem tile_19186_minimum : MinimumThree 0b1011 0b1010 0b0110 2 := by
  constructor
  · refine ⟨[⟨0xC8008000A6C06AC0, 4, 5, 7, 8, 10, 1⟩,
     ⟨0x6A6AC0C0AA00AA00, 3, 5, 6, 7, 8, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_19186_correct
  · have sep : Distinct 0b1011 0b1010 0b0110 [(2, 7), (5, 7), (11, 2), (3, 1), (10, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_19186_minimum

theorem tile_20297_minimum : MinimumThree 0b0111 0b0101 0b1010 2 := by
  constructor
  · refine ⟨[⟨0x80808000EA406AC0, 3, 4, 7, 8, 9, 1⟩,
     ⟨0x7800F00066AACC00, 2, 3, 4, 6, 7, 1⟩,
     ⟨0x0000CC000000A0A0, 2, 5, 6, 8, 0, 1⟩],
      ⟨9, 11, 12, 13, 14, 10⟩, ?_, rfl, rfl⟩
    exact tile_20297_correct
  · have sep : Distinct 0b0111 0b0101 0b1010 [(1, 7), (6, 3), (10, 6), (7, 6), (8, 0)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_20297_minimum

theorem tile_20325_minimum : MinimumThree 0b1111 0b0101 0b1000 2 := by
  constructor
  · refine ⟨[⟨0x8000A0006080CA40, 4, 5, 6, 7, 12, 1⟩,
     ⟨0x7800F00066AACC00, 2, 3, 4, 6, 7, 1⟩,
     ⟨0x0000CC000000A0A0, 2, 5, 6, 8, 0, 1⟩],
      ⟨9, 11, 12, 13, 14, 10⟩, ?_, rfl, rfl⟩
    exact tile_20325_correct
  · have sep : Distinct 0b1111 0b0101 0b1000 [(1, 7), (6, 3), (12, 6), (12, 3), (1, 0)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_20325_minimum

theorem tile_20342_minimum : MinimumThree 0b0011 0b0111 0b1010 2 := by
  constructor
  · refine ⟨[⟨0xA0808000CA606AC0, 3, 4, 7, 8, 9, 1⟩,
     ⟨0xCC00CC000000A0A0, 3, 5, 7, 8, 9, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 3, 6, 7, 0, 1⟩],
      ⟨9, 10, 11, 13, 14, 12⟩, ?_, rfl, rfl⟩
    exact tile_20342_correct
  · have sep : Distinct 0b0011 0b0111 0b1010 [(1, 7), (6, 3), (12, 6), (15, 0), (3, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_20342_minimum

theorem tile_20343_minimum : MinimumThree 0b1011 0b0001 0b1011 2 := by
  constructor
  · refine ⟨[⟨0xCC00CC006AC0CAC0, 3, 5, 6, 8, 10, 1⟩,
     ⟨0x4C00A000AA000AA0, 2, 5, 7, 8, 10, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 3, 6, 7, 0, 1⟩],
      ⟨9, 10, 11, 13, 12, 14⟩, ?_, rfl, rfl⟩
    exact tile_20343_correct
  · have sep : Distinct 0b1011 0b0001 0b1011 [(1, 7), (6, 5), (11, 4), (9, 1), (3, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_20343_minimum

theorem tile_20350_minimum : MinimumThree 0b1011 0b0011 0b1010 2 := by
  constructor
  · refine ⟨[⟨0x8000A0806AC0CA60, 3, 5, 6, 8, 10, 1⟩,
     ⟨0xCC00CC000000A0A0, 3, 5, 7, 8, 9, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 3, 6, 7, 0, 1⟩],
      ⟨9, 10, 11, 13, 14, 12⟩, ?_, rfl, rfl⟩
    exact tile_20350_correct
  · have sep : Distinct 0b1011 0b0011 0b1010 [(1, 7), (6, 6), (10, 1), (12, 5), (1, 0), (3, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_20350_minimum

theorem tile_20351_minimum : MinimumThree 0b0011 0b0101 0b1011 2 := by
  constructor
  · refine ⟨[⟨0xA0008000CAC06AC0, 3, 4, 7, 8, 9, 1⟩,
     ⟨0xCC00CC00AA000AA0, 2, 5, 7, 8, 10, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 3, 6, 7, 0, 1⟩],
      ⟨9, 10, 11, 13, 14, 12⟩, ?_, rfl, rfl⟩
    exact tile_20351_correct
  · have sep : Distinct 0b0011 0b0101 0b1011 [(1, 7), (6, 3), (10, 6), (3, 7), (9, 0)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_20351_minimum

theorem tile_21216_minimum : MinimumThree 0b0101 0b0101 0b1011 2 := by
  constructor
  · refine ⟨[⟨0xC8008000A6C06AC0, 3, 4, 7, 8, 9, 1⟩,
     ⟨0xF0F0000066AACC00, 2, 4, 5, 6, 8, 1⟩,
     ⟨0x000000A000000088, 2, 6, 7, 0, 0, 1⟩],
      ⟨9, 10, 11, 13, 14, 12⟩, ?_, rfl, rfl⟩
    exact tile_21216_correct
  · have sep : Distinct 0b0101 0b0101 0b1011 [(1, 7), (6, 3), (11, 4), (11, 1), (5, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_21216_minimum

theorem tile_21225_minimum : MinimumThree 0b0111 0b0100 0b1011 2 := by
  constructor
  · refine ⟨[⟨0xC8008000A6C06AC0, 3, 4, 7, 8, 9, 1⟩,
     ⟨0xF0F0000066AACC00, 2, 4, 5, 6, 8, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 13, 14, 12⟩, ?_, rfl, rfl⟩
    exact tile_21225_correct
  · have sep : Distinct 0b0111 0b0100 0b1011 [(1, 7), (6, 3), (10, 6), (7, 6), (8, 0)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_21225_minimum

theorem tile_21240_minimum : MinimumThree 0b1101 0b0101 0b1001 2 := by
  constructor
  · refine ⟨[⟨0x8000A0806AC0CA60, 4, 5, 6, 7, 11, 1⟩,
     ⟨0xF0F0000066AACC00, 2, 4, 5, 6, 8, 1⟩,
     ⟨0x000000A000000088, 2, 6, 7, 0, 0, 1⟩],
      ⟨9, 10, 11, 13, 14, 12⟩, ?_, rfl, rfl⟩
    exact tile_21240_correct
  · have sep : Distinct 0b1101 0b0101 0b1001 [(1, 7), (6, 3), (11, 4), (9, 1), (5, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_21240_minimum

theorem tile_21247_minimum : MinimumThree 0b1111 0b0100 0b1001 2 := by
  constructor
  · refine ⟨[⟨0x8000A0806AC0CA60, 4, 5, 6, 7, 11, 1⟩,
     ⟨0xF0F0000066AACC00, 2, 4, 5, 6, 8, 1⟩,
     ⟨0x000000C0000000A0, 2, 3, 6, 0, 0, 1⟩],
      ⟨9, 10, 11, 13, 14, 12⟩, ?_, rfl, rfl⟩
    exact tile_21247_correct
  · have sep : Distinct 0b1111 0b0100 0b1001 [(1, 7), (6, 3), (12, 6), (7, 4), (12, 3)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_21247_minimum

theorem tile_21271_minimum : MinimumThree 0b1001 0b0011 0b1011 2 := by
  constructor
  · refine ⟨[⟨0xAA008000C0C06AC0, 3, 5, 6, 8, 10, 1⟩,
     ⟨0xF0F0000066AACC00, 2, 3, 5, 7, 8, 1⟩,
     ⟨0x000000A000000088, 2, 6, 7, 0, 0, 1⟩],
      ⟨9, 10, 11, 13, 14, 12⟩, ?_, rfl, rfl⟩
    exact tile_21271_correct
  · have sep : Distinct 0b1001 0b0011 0b1011 [(1, 7), (6, 6), (8, 5), (13, 2), (11, 5)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_21271_minimum

theorem tile_21860_minimum : MinimumThree 0b0111 0b1111 0b0100 2 := by
  constructor
  · refine ⟨[⟨0x8000A08060C0CA60, 4, 5, 7, 8, 12, 1⟩,
     ⟨0x38F00000B4CCF000, 2, 3, 4, 6, 7, 1⟩,
     ⟨0x00006AC00000A0A0, 2, 3, 6, 7, 0, 1⟩],
      ⟨9, 10, 11, 12, 13, 14⟩, ?_, rfl, rfl⟩
    exact tile_21860_correct
  · have sep : Distinct 0b0111 0b1111 0b0100 [(1, 7), (4, 7), (11, 2), (6, 1), (6, 7)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_21860_minimum

theorem tile_24389_minimum : MinimumThree 0b1011 0b0011 0b1011 2 := by
  constructor
  · refine ⟨[⟨0x8A00A08060C0CA60, 3, 5, 6, 8, 11, 1⟩,
     ⟨0xE6AA4C006AC06AC0, 2, 3, 6, 7, 8, 1⟩,
     ⟨0x0000CC000000A0A0, 2, 5, 6, 8, 0, 1⟩],
      ⟨9, 11, 12, 13, 14, 10⟩, ?_, rfl, rfl⟩
    exact tile_24389_correct
  · have sep : Distinct 0b1011 0b0011 0b1011 [(1, 7), (6, 5), (10, 6), (11, 3), (1, 0)] := by
      unfold Distinct
      decide +kernel
    exact fun _ _ ok => lower sep ok
#print axioms tile_24389_minimum

end Products.Sites
