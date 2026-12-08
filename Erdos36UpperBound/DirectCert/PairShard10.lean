module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard09
public import Erdos36UpperBound.DirectData.A10
public import Erdos36UpperBound.DirectData.B10

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_070 : verifyBlockPair A_070 B_076 126 1125899906842624 16 = some 55704902685121158653 := by decide +kernel
theorem pair_071 : verifyBlockPair A_071 B_075 126 1125899906842624 16 = some 69702341885620479964 := by decide +kernel
theorem pair_072 : verifyBlockPair A_072 B_074 126 1125899906842624 16 = some 73786976294838206464 := by decide +kernel
theorem pair_073 : verifyBlockPair A_073 B_073 126 1125899906842624 16 = some 73786976294838206464 := by decide +kernel
theorem pair_074 : verifyBlockPair A_074 B_072 126 1125899906842624 16 = some 73786976294838206464 := by decide +kernel
theorem pair_075 : verifyBlockPair A_075 B_071 126 1125899906842624 16 = some 73786976294837472850 := by decide +kernel
theorem pair_076 : verifyBlockPair A_076 B_070 126 1125899906842624 16 = some 71780510642926972071 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
