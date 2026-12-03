import Cloud.Route.Crop.HistoricalPart0464
import Cloud.Route.Crop.HistoricalPart0465
import Cloud.Route.Crop.HistoricalPart0466
import Cloud.Route.Crop.HistoricalPart0467
import Cloud.Route.Crop.HistoricalPart0468
import Cloud.Route.Crop.HistoricalPart0469
import Cloud.Route.Crop.HistoricalPart0470
import Cloud.Route.Crop.HistoricalPart0471
import Cloud.Route.Crop.HistoricalPart0472
import Cloud.Route.Crop.HistoricalPart0473
import Cloud.Route.Crop.HistoricalPart0474
import Cloud.Route.Crop.HistoricalPart0475
import Cloud.Route.Crop.HistoricalPart0476
import Cloud.Route.Crop.HistoricalPart0477
import Cloud.Route.Crop.HistoricalPart0478
import Cloud.Route.Crop.HistoricalPart0479
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0029
theorem good : CloudAdaptive.Good mixedView stationaryView [464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479] := by
  apply CloudAdaptive.good_cons HistoricalPart0464.partOK
  apply CloudAdaptive.good_cons HistoricalPart0465.partOK
  apply CloudAdaptive.good_cons HistoricalPart0466.partOK
  apply CloudAdaptive.good_cons HistoricalPart0467.partOK
  apply CloudAdaptive.good_cons HistoricalPart0468.partOK
  apply CloudAdaptive.good_cons HistoricalPart0469.partOK
  apply CloudAdaptive.good_cons HistoricalPart0470.partOK
  apply CloudAdaptive.good_cons HistoricalPart0471.partOK
  apply CloudAdaptive.good_cons HistoricalPart0472.partOK
  apply CloudAdaptive.good_cons HistoricalPart0473.partOK
  apply CloudAdaptive.good_cons HistoricalPart0474.partOK
  apply CloudAdaptive.good_cons HistoricalPart0475.partOK
  apply CloudAdaptive.good_cons HistoricalPart0476.partOK
  apply CloudAdaptive.good_cons HistoricalPart0477.partOK
  apply CloudAdaptive.good_cons HistoricalPart0478.partOK
  apply CloudAdaptive.good_cons HistoricalPart0479.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0029
