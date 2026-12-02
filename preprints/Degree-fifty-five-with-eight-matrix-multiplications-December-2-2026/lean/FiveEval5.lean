import FiveEvalData
namespace Coverage.Five
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row20 : evalRow 20 = values[20]?.getD #[] := by decide +kernel
end Coverage.Five
