import Cloud.Route.Crop.HistoricalPart0128
import Cloud.Route.Crop.HistoricalPart0129
import Cloud.Route.Crop.HistoricalPart0130
import Cloud.Route.Crop.HistoricalPart0131
import Cloud.Route.Crop.HistoricalPart0132
import Cloud.Route.Crop.HistoricalPart0133
import Cloud.Route.Crop.HistoricalPart0134
import Cloud.Route.Crop.HistoricalPart0135
import Cloud.Route.Crop.HistoricalPart0136
import Cloud.Route.Crop.HistoricalPart0137
import Cloud.Route.Crop.HistoricalPart0138
import Cloud.Route.Crop.HistoricalPart0139
import Cloud.Route.Crop.HistoricalPart0140
import Cloud.Route.Crop.HistoricalPart0141
import Cloud.Route.Crop.HistoricalPart0142
import Cloud.Route.Crop.HistoricalPart0143
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0008
theorem good : CloudAdaptive.Good mixedView stationaryView [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143] := by
  apply CloudAdaptive.good_cons HistoricalPart0128.partOK
  apply CloudAdaptive.good_cons HistoricalPart0129.partOK
  apply CloudAdaptive.good_cons HistoricalPart0130.partOK
  apply CloudAdaptive.good_cons HistoricalPart0131.partOK
  apply CloudAdaptive.good_cons HistoricalPart0132.partOK
  apply CloudAdaptive.good_cons HistoricalPart0133.partOK
  apply CloudAdaptive.good_cons HistoricalPart0134.partOK
  apply CloudAdaptive.good_cons HistoricalPart0135.partOK
  apply CloudAdaptive.good_cons HistoricalPart0136.partOK
  apply CloudAdaptive.good_cons HistoricalPart0137.partOK
  apply CloudAdaptive.good_cons HistoricalPart0138.partOK
  apply CloudAdaptive.good_cons HistoricalPart0139.partOK
  apply CloudAdaptive.good_cons HistoricalPart0140.partOK
  apply CloudAdaptive.good_cons HistoricalPart0141.partOK
  apply CloudAdaptive.good_cons HistoricalPart0142.partOK
  apply CloudAdaptive.good_cons HistoricalPart0143.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0008
