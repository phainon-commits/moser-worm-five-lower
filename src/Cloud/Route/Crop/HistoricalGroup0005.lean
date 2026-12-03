import Cloud.Route.Crop.HistoricalPart0080
import Cloud.Route.Crop.HistoricalPart0081
import Cloud.Route.Crop.HistoricalPart0082
import Cloud.Route.Crop.HistoricalPart0083
import Cloud.Route.Crop.HistoricalPart0084
import Cloud.Route.Crop.HistoricalPart0085
import Cloud.Route.Crop.HistoricalPart0086
import Cloud.Route.Crop.HistoricalPart0087
import Cloud.Route.Crop.HistoricalPart0088
import Cloud.Route.Crop.HistoricalPart0089
import Cloud.Route.Crop.HistoricalPart0090
import Cloud.Route.Crop.HistoricalPart0091
import Cloud.Route.Crop.HistoricalPart0092
import Cloud.Route.Crop.HistoricalPart0093
import Cloud.Route.Crop.HistoricalPart0094
import Cloud.Route.Crop.HistoricalPart0095
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0005
theorem good : CloudAdaptive.Good mixedView stationaryView [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95] := by
  apply CloudAdaptive.good_cons HistoricalPart0080.partOK
  apply CloudAdaptive.good_cons HistoricalPart0081.partOK
  apply CloudAdaptive.good_cons HistoricalPart0082.partOK
  apply CloudAdaptive.good_cons HistoricalPart0083.partOK
  apply CloudAdaptive.good_cons HistoricalPart0084.partOK
  apply CloudAdaptive.good_cons HistoricalPart0085.partOK
  apply CloudAdaptive.good_cons HistoricalPart0086.partOK
  apply CloudAdaptive.good_cons HistoricalPart0087.partOK
  apply CloudAdaptive.good_cons HistoricalPart0088.partOK
  apply CloudAdaptive.good_cons HistoricalPart0089.partOK
  apply CloudAdaptive.good_cons HistoricalPart0090.partOK
  apply CloudAdaptive.good_cons HistoricalPart0091.partOK
  apply CloudAdaptive.good_cons HistoricalPart0092.partOK
  apply CloudAdaptive.good_cons HistoricalPart0093.partOK
  apply CloudAdaptive.good_cons HistoricalPart0094.partOK
  apply CloudAdaptive.good_cons HistoricalPart0095.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0005
