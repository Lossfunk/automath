import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row20 : evalRow 20 = values[20]?.getD #[] := by decide +kernel
theorem row21 : evalRow 21 = values[21]?.getD #[] := by decide +kernel
theorem row22 : evalRow 22 = values[22]?.getD #[] := by decide +kernel
theorem row23 : evalRow 23 = values[23]?.getD #[] := by decide +kernel
end Coverage.Eight
