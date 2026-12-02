import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row28 : evalRow 28 = values[28]?.getD #[] := by decide +kernel
theorem row29 : evalRow 29 = values[29]?.getD #[] := by decide +kernel
theorem row30 : evalRow 30 = values[30]?.getD #[] := by decide +kernel
theorem row31 : evalRow 31 = values[31]?.getD #[] := by decide +kernel
end Coverage.Eight
