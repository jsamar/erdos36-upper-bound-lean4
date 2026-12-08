module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard13
public import Erdos36UpperBound.DirectData.A14
public import Erdos36UpperBound.DirectData.B06

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_098 : verifyBlockPair A_098 B_048 126 1125899906842624 16 = some 26588542681899484086 := by decide +kernel
theorem pair_099 : verifyBlockPair A_099 B_047 126 1125899906842624 16 = some 19475647477322374821 := by decide +kernel
theorem pair_100 : verifyBlockPair A_100 B_046 126 1125899906842624 16 = some 24106969631228742195 := by decide +kernel
theorem pair_101 : verifyBlockPair A_101 B_045 126 1125899906842624 16 = some 25991647316239288180 := by decide +kernel
theorem pair_102 : verifyBlockPair A_102 B_044 126 1125899906842624 16 = some 31769175637004318457 := by decide +kernel
theorem pair_103 : verifyBlockPair A_103 B_043 126 1125899906842624 16 = some 70622011318582521787 := by decide +kernel
theorem pair_104 : verifyBlockPair A_104 B_042 126 1125899906842624 16 = some 71350492319601079062 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
