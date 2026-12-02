import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row48 : evalRow 48 = values[48]?.getD #[] := by decide +kernel
theorem row49 : evalRow 49 = values[49]?.getD #[] := by decide +kernel
theorem row50 : evalRow 50 = values[50]?.getD #[] := by decide +kernel
theorem row51 : evalRow 51 = values[51]?.getD #[] := by decide +kernel
end Coverage.Eight
