import Historical329Data
open MoserWorm MoserWorm.LowerBound.Certificate FifthStrict.HistoricalFan
namespace FifthStrict.Historical329
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem verified4 : aboveScreen b4 f4 = true := by decide +kernel
#print axioms verified4
end FifthStrict.Historical329
