import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row36 : evalRow 36 = values[36]?.getD #[] := by decide +kernel
theorem row37 : evalRow 37 = values[37]?.getD #[] := by decide +kernel
theorem row38 : evalRow 38 = values[38]?.getD #[] := by decide +kernel
theorem row39 : evalRow 39 = values[39]?.getD #[] := by decide +kernel
end Coverage.Eight
