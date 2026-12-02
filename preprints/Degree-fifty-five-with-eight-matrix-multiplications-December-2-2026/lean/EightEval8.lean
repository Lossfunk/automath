import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row32 : evalRow 32 = values[32]?.getD #[] := by decide +kernel
theorem row33 : evalRow 33 = values[33]?.getD #[] := by decide +kernel
theorem row34 : evalRow 34 = values[34]?.getD #[] := by decide +kernel
theorem row35 : evalRow 35 = values[35]?.getD #[] := by decide +kernel
end Coverage.Eight
