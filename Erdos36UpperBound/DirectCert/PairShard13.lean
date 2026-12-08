module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard12
public import Erdos36UpperBound.DirectData.A13
public import Erdos36UpperBound.DirectData.B07

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_091 : verifyBlockPair A_091 B_055 126 1125899906842624 16 = some 73435041561983966697 := by decide +kernel
theorem pair_092 : verifyBlockPair A_092 B_054 126 1125899906842624 16 = some 59478025504454914910 := by decide +kernel
theorem pair_093 : verifyBlockPair A_093 B_053 126 1125899906842624 16 = some 31492258257859023220 := by decide +kernel
theorem pair_094 : verifyBlockPair A_094 B_052 126 1125899906842624 16 = some 31851110454092478941 := by decide +kernel
theorem pair_095 : verifyBlockPair A_095 B_051 126 1125899906842624 16 = some 58676565816283555788 := by decide +kernel
theorem pair_096 : verifyBlockPair A_096 B_050 126 1125899906842624 16 = some 73150662374520934563 := by decide +kernel
theorem pair_097 : verifyBlockPair A_097 B_049 126 1125899906842624 16 = some 54208968538379556593 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
