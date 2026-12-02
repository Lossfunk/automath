import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row40 : evalRow 40 = values[40]?.getD #[] := by decide +kernel
theorem row41 : evalRow 41 = values[41]?.getD #[] := by decide +kernel
theorem row42 : evalRow 42 = values[42]?.getD #[] := by decide +kernel
theorem row43 : evalRow 43 = values[43]?.getD #[] := by decide +kernel
end Coverage.Eight
