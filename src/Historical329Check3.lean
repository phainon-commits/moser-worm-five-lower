import Historical329Data
open MoserWorm MoserWorm.LowerBound.Certificate FifthStrict.HistoricalFan
namespace FifthStrict.Historical329
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem verified3 : aboveScreen b3 f3 = true := by decide +kernel
#print axioms verified3
end FifthStrict.Historical329
