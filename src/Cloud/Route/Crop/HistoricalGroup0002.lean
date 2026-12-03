import Cloud.Route.Crop.HistoricalPart0032
import Cloud.Route.Crop.HistoricalPart0033
import Cloud.Route.Crop.HistoricalPart0034
import Cloud.Route.Crop.HistoricalPart0035
import Cloud.Route.Crop.HistoricalPart0036
import Cloud.Route.Crop.HistoricalPart0037
import Cloud.Route.Crop.HistoricalPart0038
import Cloud.Route.Crop.HistoricalPart0039
import Cloud.Route.Crop.HistoricalPart0040
import Cloud.Route.Crop.HistoricalPart0041
import Cloud.Route.Crop.HistoricalPart0042
import Cloud.Route.Crop.HistoricalPart0043
import Cloud.Route.Crop.HistoricalPart0044
import Cloud.Route.Crop.HistoricalPart0045
import Cloud.Route.Crop.HistoricalPart0046
import Cloud.Route.Crop.HistoricalPart0047
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0002
theorem good : CloudAdaptive.Good mixedView stationaryView [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] := by
  apply CloudAdaptive.good_cons HistoricalPart0032.partOK
  apply CloudAdaptive.good_cons HistoricalPart0033.partOK
  apply CloudAdaptive.good_cons HistoricalPart0034.partOK
  apply CloudAdaptive.good_cons HistoricalPart0035.partOK
  apply CloudAdaptive.good_cons HistoricalPart0036.partOK
  apply CloudAdaptive.good_cons HistoricalPart0037.partOK
  apply CloudAdaptive.good_cons HistoricalPart0038.partOK
  apply CloudAdaptive.good_cons HistoricalPart0039.partOK
  apply CloudAdaptive.good_cons HistoricalPart0040.partOK
  apply CloudAdaptive.good_cons HistoricalPart0041.partOK
  apply CloudAdaptive.good_cons HistoricalPart0042.partOK
  apply CloudAdaptive.good_cons HistoricalPart0043.partOK
  apply CloudAdaptive.good_cons HistoricalPart0044.partOK
  apply CloudAdaptive.good_cons HistoricalPart0045.partOK
  apply CloudAdaptive.good_cons HistoricalPart0046.partOK
  apply CloudAdaptive.good_cons HistoricalPart0047.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0002
