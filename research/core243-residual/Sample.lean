import Residual
/-! Partitioned residual certificate. -/
namespace Core243Residual
set_option maxHeartbeats 0
set_option maxRecDepth 16384
private theorem chunk44 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [16777183, 1048447, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [25161727] 16777184 → False := by
  refine chunk_sound C [] ?_ 2048 [16777183, 1048447, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [25161727] 16777184 (by decide) ?_
  · simp
  · decide +kernel

end Core243Residual
