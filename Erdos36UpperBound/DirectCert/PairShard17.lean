module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard16
public import Erdos36UpperBound.DirectData.A17
public import Erdos36UpperBound.DirectData.B03

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_119 : verifyBlockPair A_119 B_027 126 1125899906842624 16 = some 163137714280375 := by decide +kernel
theorem pair_120 : verifyBlockPair A_120 B_026 126 1125899906842624 16 = some 7461131967915199186 := by decide +kernel
theorem pair_121 : verifyBlockPair A_121 B_025 126 1125899906842624 16 = some 52874005528792531012 := by decide +kernel
theorem pair_122 : verifyBlockPair A_122 B_024 126 1125899906842624 16 = some 73670735412535214285 := by decide +kernel
theorem pair_123 : verifyBlockPair A_123 B_023 126 1125899906842624 16 = some 71227838077296900628 := by decide +kernel
theorem pair_124 : verifyBlockPair A_124 B_022 126 1125899906842624 16 = some 65869892011488124401 := by decide +kernel
theorem pair_125 : verifyBlockPair A_125 B_021 126 1125899906842624 16 = some 48248251842791865785 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
