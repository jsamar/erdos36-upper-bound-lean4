module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard02
public import Erdos36UpperBound.DirectData.A03
public import Erdos36UpperBound.DirectData.B17

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_021 : verifyBlockPair A_021 B_125 126 1125899906842624 16 = some 48248251848566322271 := by decide +kernel
theorem pair_022 : verifyBlockPair A_022 B_124 126 1125899906842624 16 = some 65869892005644558078 := by decide +kernel
theorem pair_023 : verifyBlockPair A_023 B_123 126 1125899906842624 16 = some 71227838077279451036 := by decide +kernel
theorem pair_024 : verifyBlockPair A_024 B_122 126 1125899906842624 16 = some 73670735412413223629 := by decide +kernel
theorem pair_025 : verifyBlockPair A_025 B_121 126 1125899906842624 16 = some 52874005526510582750 := by decide +kernel
theorem pair_026 : verifyBlockPair A_026 B_120 126 1125899906842624 16 = some 7461131970321389942 := by decide +kernel
theorem pair_027 : verifyBlockPair A_027 B_119 126 1125899906842624 16 = some 163137712268798 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
