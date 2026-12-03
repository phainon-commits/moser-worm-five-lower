import Historical329Data
open MoserWorm MoserWorm.LowerBound.Certificate FifthStrict.HistoricalFan
namespace FifthStrict.Historical329
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem verified2 : aboveScreen b2 f2 = true := by decide +kernel
#print axioms verified2
end FifthStrict.Historical329
