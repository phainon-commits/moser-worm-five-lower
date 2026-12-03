import Historical329Data
open MoserWorm MoserWorm.LowerBound.Certificate FifthStrict.HistoricalFan
namespace FifthStrict.Historical329
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem verified1 : aboveScreen b1 f1 = true := by decide +kernel
#print axioms verified1
end FifthStrict.Historical329
