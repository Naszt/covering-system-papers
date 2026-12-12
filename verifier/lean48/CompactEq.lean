import Inline48
namespace Cover48.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem compact_eq : compact raw = Replay.fromTree nodes := by
  apply Replay.ext
  native_decide

#print axioms compact_eq
end Cover48.Cert