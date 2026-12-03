import Cloud.Route.Crop.HistoricalPart0304
import Cloud.Route.Crop.HistoricalPart0305
import Cloud.Route.Crop.HistoricalPart0306
import Cloud.Route.Crop.HistoricalPart0307
import Cloud.Route.Crop.HistoricalPart0308
import Cloud.Route.Crop.HistoricalPart0309
import Cloud.Route.Crop.HistoricalPart0310
import Cloud.Route.Crop.HistoricalPart0311
import Cloud.Route.Crop.HistoricalPart0312
import Cloud.Route.Crop.HistoricalPart0313
import Cloud.Route.Crop.HistoricalPart0314
import Cloud.Route.Crop.HistoricalPart0315
import Cloud.Route.Crop.HistoricalPart0316
import Cloud.Route.Crop.HistoricalPart0317
import Cloud.Route.Crop.HistoricalPart0318
import Cloud.Route.Crop.HistoricalPart0319
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0019
theorem good : CloudAdaptive.Good mixedView stationaryView [304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319] := by
  apply CloudAdaptive.good_cons HistoricalPart0304.partOK
  apply CloudAdaptive.good_cons HistoricalPart0305.partOK
  apply CloudAdaptive.good_cons HistoricalPart0306.partOK
  apply CloudAdaptive.good_cons HistoricalPart0307.partOK
  apply CloudAdaptive.good_cons HistoricalPart0308.partOK
  apply CloudAdaptive.good_cons HistoricalPart0309.partOK
  apply CloudAdaptive.good_cons HistoricalPart0310.partOK
  apply CloudAdaptive.good_cons HistoricalPart0311.partOK
  apply CloudAdaptive.good_cons HistoricalPart0312.partOK
  apply CloudAdaptive.good_cons HistoricalPart0313.partOK
  apply CloudAdaptive.good_cons HistoricalPart0314.partOK
  apply CloudAdaptive.good_cons HistoricalPart0315.partOK
  apply CloudAdaptive.good_cons HistoricalPart0316.partOK
  apply CloudAdaptive.good_cons HistoricalPart0317.partOK
  apply CloudAdaptive.good_cons HistoricalPart0318.partOK
  apply CloudAdaptive.good_cons HistoricalPart0319.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0019
