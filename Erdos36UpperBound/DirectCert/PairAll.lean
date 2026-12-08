module

public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.PairShard00
public import Erdos36UpperBound.DirectCert.PairShard01
public import Erdos36UpperBound.DirectCert.PairShard02
public import Erdos36UpperBound.DirectCert.PairShard03
public import Erdos36UpperBound.DirectCert.PairShard04
public import Erdos36UpperBound.DirectCert.PairShard05
public import Erdos36UpperBound.DirectCert.PairShard06
public import Erdos36UpperBound.DirectCert.PairShard07
public import Erdos36UpperBound.DirectCert.PairShard08
public import Erdos36UpperBound.DirectCert.PairShard09
public import Erdos36UpperBound.DirectCert.PairShard10
public import Erdos36UpperBound.DirectCert.PairShard11
public import Erdos36UpperBound.DirectCert.PairShard12
public import Erdos36UpperBound.DirectCert.PairShard13
public import Erdos36UpperBound.DirectCert.PairShard14
public import Erdos36UpperBound.DirectCert.PairShard15
public import Erdos36UpperBound.DirectCert.PairShard16
public import Erdos36UpperBound.DirectCert.PairShard17
public import Erdos36UpperBound.DirectCert.PairShard18
public import Erdos36UpperBound.DirectCert.PairShard19
public import Erdos36UpperBound.DirectCert.PairShard20

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxRecDepth 4096

theorem As_list_len : As_list.length = R_blocks := rfl
theorem Bs_list_len : Bs_list.length = R_blocks := rfl
theorem Ss_list_len : Ss_list.length = R_blocks := rfl

theorem all_pairs_ok : ∀ (r : Nat) (hr : r < R_blocks),
    verifyBlockPair (As_list[r]'(by rw [As_list_len]; exact hr))
                    (Bs_list[R_blocks - 1 - r]'(by rw [Bs_list_len]; omega))
                    b_bits D_scale d_depth = some (Ss_list[r]'(by rw [Ss_list_len]; exact hr)) := by
  intro r hr
  revert hr
  match r with
  | 0 => intro _; exact pair_000
  | 1 => intro _; exact pair_001
  | 2 => intro _; exact pair_002
  | 3 => intro _; exact pair_003
  | 4 => intro _; exact pair_004
  | 5 => intro _; exact pair_005
  | 6 => intro _; exact pair_006
  | 7 => intro _; exact pair_007
  | 8 => intro _; exact pair_008
  | 9 => intro _; exact pair_009
  | 10 => intro _; exact pair_010
  | 11 => intro _; exact pair_011
  | 12 => intro _; exact pair_012
  | 13 => intro _; exact pair_013
  | 14 => intro _; exact pair_014
  | 15 => intro _; exact pair_015
  | 16 => intro _; exact pair_016
  | 17 => intro _; exact pair_017
  | 18 => intro _; exact pair_018
  | 19 => intro _; exact pair_019
  | 20 => intro _; exact pair_020
  | 21 => intro _; exact pair_021
  | 22 => intro _; exact pair_022
  | 23 => intro _; exact pair_023
  | 24 => intro _; exact pair_024
  | 25 => intro _; exact pair_025
  | 26 => intro _; exact pair_026
  | 27 => intro _; exact pair_027
  | 28 => intro _; exact pair_028
  | 29 => intro _; exact pair_029
  | 30 => intro _; exact pair_030
  | 31 => intro _; exact pair_031
  | 32 => intro _; exact pair_032
  | 33 => intro _; exact pair_033
  | 34 => intro _; exact pair_034
  | 35 => intro _; exact pair_035
  | 36 => intro _; exact pair_036
  | 37 => intro _; exact pair_037
  | 38 => intro _; exact pair_038
  | 39 => intro _; exact pair_039
  | 40 => intro _; exact pair_040
  | 41 => intro _; exact pair_041
  | 42 => intro _; exact pair_042
  | 43 => intro _; exact pair_043
  | 44 => intro _; exact pair_044
  | 45 => intro _; exact pair_045
  | 46 => intro _; exact pair_046
  | 47 => intro _; exact pair_047
  | 48 => intro _; exact pair_048
  | 49 => intro _; exact pair_049
  | 50 => intro _; exact pair_050
  | 51 => intro _; exact pair_051
  | 52 => intro _; exact pair_052
  | 53 => intro _; exact pair_053
  | 54 => intro _; exact pair_054
  | 55 => intro _; exact pair_055
  | 56 => intro _; exact pair_056
  | 57 => intro _; exact pair_057
  | 58 => intro _; exact pair_058
  | 59 => intro _; exact pair_059
  | 60 => intro _; exact pair_060
  | 61 => intro _; exact pair_061
  | 62 => intro _; exact pair_062
  | 63 => intro _; exact pair_063
  | 64 => intro _; exact pair_064
  | 65 => intro _; exact pair_065
  | 66 => intro _; exact pair_066
  | 67 => intro _; exact pair_067
  | 68 => intro _; exact pair_068
  | 69 => intro _; exact pair_069
  | 70 => intro _; exact pair_070
  | 71 => intro _; exact pair_071
  | 72 => intro _; exact pair_072
  | 73 => intro _; exact pair_073
  | 74 => intro _; exact pair_074
  | 75 => intro _; exact pair_075
  | 76 => intro _; exact pair_076
  | 77 => intro _; exact pair_077
  | 78 => intro _; exact pair_078
  | 79 => intro _; exact pair_079
  | 80 => intro _; exact pair_080
  | 81 => intro _; exact pair_081
  | 82 => intro _; exact pair_082
  | 83 => intro _; exact pair_083
  | 84 => intro _; exact pair_084
  | 85 => intro _; exact pair_085
  | 86 => intro _; exact pair_086
  | 87 => intro _; exact pair_087
  | 88 => intro _; exact pair_088
  | 89 => intro _; exact pair_089
  | 90 => intro _; exact pair_090
  | 91 => intro _; exact pair_091
  | 92 => intro _; exact pair_092
  | 93 => intro _; exact pair_093
  | 94 => intro _; exact pair_094
  | 95 => intro _; exact pair_095
  | 96 => intro _; exact pair_096
  | 97 => intro _; exact pair_097
  | 98 => intro _; exact pair_098
  | 99 => intro _; exact pair_099
  | 100 => intro _; exact pair_100
  | 101 => intro _; exact pair_101
  | 102 => intro _; exact pair_102
  | 103 => intro _; exact pair_103
  | 104 => intro _; exact pair_104
  | 105 => intro _; exact pair_105
  | 106 => intro _; exact pair_106
  | 107 => intro _; exact pair_107
  | 108 => intro _; exact pair_108
  | 109 => intro _; exact pair_109
  | 110 => intro _; exact pair_110
  | 111 => intro _; exact pair_111
  | 112 => intro _; exact pair_112
  | 113 => intro _; exact pair_113
  | 114 => intro _; exact pair_114
  | 115 => intro _; exact pair_115
  | 116 => intro _; exact pair_116
  | 117 => intro _; exact pair_117
  | 118 => intro _; exact pair_118
  | 119 => intro _; exact pair_119
  | 120 => intro _; exact pair_120
  | 121 => intro _; exact pair_121
  | 122 => intro _; exact pair_122
  | 123 => intro _; exact pair_123
  | 124 => intro _; exact pair_124
  | 125 => intro _; exact pair_125
  | 126 => intro _; exact pair_126
  | 127 => intro _; exact pair_127
  | 128 => intro _; exact pair_128
  | 129 => intro _; exact pair_129
  | 130 => intro _; exact pair_130
  | 131 => intro _; exact pair_131
  | 132 => intro _; exact pair_132
  | 133 => intro _; exact pair_133
  | 134 => intro _; exact pair_134
  | 135 => intro _; exact pair_135
  | 136 => intro _; exact pair_136
  | 137 => intro _; exact pair_137
  | 138 => intro _; exact pair_138
  | 139 => intro _; exact pair_139
  | 140 => intro _; exact pair_140
  | 141 => intro _; exact pair_141
  | 142 => intro _; exact pair_142
  | 143 => intro _; exact pair_143
  | 144 => intro _; exact pair_144
  | 145 => intro _; exact pair_145
  | 146 => intro _; exact pair_146
  | n + 147 => intro h; exact absurd h (by unfold R_blocks; omega)

end Erdos36UpperBound.DirectCert

end
