import SixEvalData
namespace Coverage.Six
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row32 : evalRow 32 = values[32]?.getD #[] := by decide +kernel
end Coverage.Six
