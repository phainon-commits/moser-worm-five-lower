import Cloud.Route.Crop.HistoricalPart0064
import Cloud.Route.Crop.HistoricalPart0065
import Cloud.Route.Crop.HistoricalPart0066
import Cloud.Route.Crop.HistoricalPart0067
import Cloud.Route.Crop.HistoricalPart0068
import Cloud.Route.Crop.HistoricalPart0069
import Cloud.Route.Crop.HistoricalPart0070
import Cloud.Route.Crop.HistoricalPart0071
import Cloud.Route.Crop.HistoricalPart0072
import Cloud.Route.Crop.HistoricalPart0073
import Cloud.Route.Crop.HistoricalPart0074
import Cloud.Route.Crop.HistoricalPart0075
import Cloud.Route.Crop.HistoricalPart0076
import Cloud.Route.Crop.HistoricalPart0077
import Cloud.Route.Crop.HistoricalPart0078
import Cloud.Route.Crop.HistoricalPart0079
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0004
theorem good : CloudAdaptive.Good mixedView stationaryView [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79] := by
  apply CloudAdaptive.good_cons HistoricalPart0064.partOK
  apply CloudAdaptive.good_cons HistoricalPart0065.partOK
  apply CloudAdaptive.good_cons HistoricalPart0066.partOK
  apply CloudAdaptive.good_cons HistoricalPart0067.partOK
  apply CloudAdaptive.good_cons HistoricalPart0068.partOK
  apply CloudAdaptive.good_cons HistoricalPart0069.partOK
  apply CloudAdaptive.good_cons HistoricalPart0070.partOK
  apply CloudAdaptive.good_cons HistoricalPart0071.partOK
  apply CloudAdaptive.good_cons HistoricalPart0072.partOK
  apply CloudAdaptive.good_cons HistoricalPart0073.partOK
  apply CloudAdaptive.good_cons HistoricalPart0074.partOK
  apply CloudAdaptive.good_cons HistoricalPart0075.partOK
  apply CloudAdaptive.good_cons HistoricalPart0076.partOK
  apply CloudAdaptive.good_cons HistoricalPart0077.partOK
  apply CloudAdaptive.good_cons HistoricalPart0078.partOK
  apply CloudAdaptive.good_cons HistoricalPart0079.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0004
