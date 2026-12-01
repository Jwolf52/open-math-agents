import CoreP2Mod
namespace A000041.CoreP
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem w16 : win 16 = true := by decide +kernel
end A000041.CoreP
