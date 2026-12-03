import Historical329Data
open MoserWorm MoserWorm.LowerBound.Certificate FifthStrict.HistoricalFan
namespace FifthStrict.Historical329
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem verified5 : aboveScreen b5 f5 = true := by decide +kernel
#print axioms verified5
end FifthStrict.Historical329
