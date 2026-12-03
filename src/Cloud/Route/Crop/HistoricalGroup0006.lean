import Cloud.Route.Crop.HistoricalPart0096
import Cloud.Route.Crop.HistoricalPart0097
import Cloud.Route.Crop.HistoricalPart0098
import Cloud.Route.Crop.HistoricalPart0099
import Cloud.Route.Crop.HistoricalPart0100
import Cloud.Route.Crop.HistoricalPart0101
import Cloud.Route.Crop.HistoricalPart0102
import Cloud.Route.Crop.HistoricalPart0103
import Cloud.Route.Crop.HistoricalPart0104
import Cloud.Route.Crop.HistoricalPart0105
import Cloud.Route.Crop.HistoricalPart0106
import Cloud.Route.Crop.HistoricalPart0107
import Cloud.Route.Crop.HistoricalPart0108
import Cloud.Route.Crop.HistoricalPart0109
import Cloud.Route.Crop.HistoricalPart0110
import Cloud.Route.Crop.HistoricalPart0111
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0006
theorem good : CloudAdaptive.Good mixedView stationaryView [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111] := by
  apply CloudAdaptive.good_cons HistoricalPart0096.partOK
  apply CloudAdaptive.good_cons HistoricalPart0097.partOK
  apply CloudAdaptive.good_cons HistoricalPart0098.partOK
  apply CloudAdaptive.good_cons HistoricalPart0099.partOK
  apply CloudAdaptive.good_cons HistoricalPart0100.partOK
  apply CloudAdaptive.good_cons HistoricalPart0101.partOK
  apply CloudAdaptive.good_cons HistoricalPart0102.partOK
  apply CloudAdaptive.good_cons HistoricalPart0103.partOK
  apply CloudAdaptive.good_cons HistoricalPart0104.partOK
  apply CloudAdaptive.good_cons HistoricalPart0105.partOK
  apply CloudAdaptive.good_cons HistoricalPart0106.partOK
  apply CloudAdaptive.good_cons HistoricalPart0107.partOK
  apply CloudAdaptive.good_cons HistoricalPart0108.partOK
  apply CloudAdaptive.good_cons HistoricalPart0109.partOK
  apply CloudAdaptive.good_cons HistoricalPart0110.partOK
  apply CloudAdaptive.good_cons HistoricalPart0111.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0006
