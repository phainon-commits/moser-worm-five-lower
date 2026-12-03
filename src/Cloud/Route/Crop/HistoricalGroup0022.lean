import Cloud.Route.Crop.HistoricalPart0352
import Cloud.Route.Crop.HistoricalPart0353
import Cloud.Route.Crop.HistoricalPart0354
import Cloud.Route.Crop.HistoricalPart0355
import Cloud.Route.Crop.HistoricalPart0356
import Cloud.Route.Crop.HistoricalPart0357
import Cloud.Route.Crop.HistoricalPart0358
import Cloud.Route.Crop.HistoricalPart0359
import Cloud.Route.Crop.HistoricalPart0360
import Cloud.Route.Crop.HistoricalPart0361
import Cloud.Route.Crop.HistoricalPart0362
import Cloud.Route.Crop.HistoricalPart0363
import Cloud.Route.Crop.HistoricalPart0364
import Cloud.Route.Crop.HistoricalPart0365
import Cloud.Route.Crop.HistoricalPart0366
import Cloud.Route.Crop.HistoricalPart0367
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0022
theorem good : CloudAdaptive.Good mixedView stationaryView [352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367] := by
  apply CloudAdaptive.good_cons HistoricalPart0352.partOK
  apply CloudAdaptive.good_cons HistoricalPart0353.partOK
  apply CloudAdaptive.good_cons HistoricalPart0354.partOK
  apply CloudAdaptive.good_cons HistoricalPart0355.partOK
  apply CloudAdaptive.good_cons HistoricalPart0356.partOK
  apply CloudAdaptive.good_cons HistoricalPart0357.partOK
  apply CloudAdaptive.good_cons HistoricalPart0358.partOK
  apply CloudAdaptive.good_cons HistoricalPart0359.partOK
  apply CloudAdaptive.good_cons HistoricalPart0360.partOK
  apply CloudAdaptive.good_cons HistoricalPart0361.partOK
  apply CloudAdaptive.good_cons HistoricalPart0362.partOK
  apply CloudAdaptive.good_cons HistoricalPart0363.partOK
  apply CloudAdaptive.good_cons HistoricalPart0364.partOK
  apply CloudAdaptive.good_cons HistoricalPart0365.partOK
  apply CloudAdaptive.good_cons HistoricalPart0366.partOK
  apply CloudAdaptive.good_cons HistoricalPart0367.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0022
