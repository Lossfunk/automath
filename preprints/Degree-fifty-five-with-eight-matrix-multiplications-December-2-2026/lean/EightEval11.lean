import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row44 : evalRow 44 = values[44]?.getD #[] := by decide +kernel
theorem row45 : evalRow 45 = values[45]?.getD #[] := by decide +kernel
theorem row46 : evalRow 46 = values[46]?.getD #[] := by decide +kernel
theorem row47 : evalRow 47 = values[47]?.getD #[] := by decide +kernel
end Coverage.Eight
