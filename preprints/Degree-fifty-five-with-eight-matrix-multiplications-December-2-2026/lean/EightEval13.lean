import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row52 : evalRow 52 = values[52]?.getD #[] := by decide +kernel
theorem row53 : evalRow 53 = values[53]?.getD #[] := by decide +kernel
theorem row54 : evalRow 54 = values[54]?.getD #[] := by decide +kernel
theorem row55 : evalRow 55 = values[55]?.getD #[] := by decide +kernel
end Coverage.Eight
