import Cloud.Route.Crop.HistoricalPart0144
import Cloud.Route.Crop.HistoricalPart0145
import Cloud.Route.Crop.HistoricalPart0146
import Cloud.Route.Crop.HistoricalPart0147
import Cloud.Route.Crop.HistoricalPart0148
import Cloud.Route.Crop.HistoricalPart0149
import Cloud.Route.Crop.HistoricalPart0150
import Cloud.Route.Crop.HistoricalPart0151
import Cloud.Route.Crop.HistoricalPart0152
import Cloud.Route.Crop.HistoricalPart0153
import Cloud.Route.Crop.HistoricalPart0154
import Cloud.Route.Crop.HistoricalPart0155
import Cloud.Route.Crop.HistoricalPart0156
import Cloud.Route.Crop.HistoricalPart0157
import Cloud.Route.Crop.HistoricalPart0158
import Cloud.Route.Crop.HistoricalPart0159
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0009
theorem good : CloudAdaptive.Good mixedView stationaryView [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159] := by
  apply CloudAdaptive.good_cons HistoricalPart0144.partOK
  apply CloudAdaptive.good_cons HistoricalPart0145.partOK
  apply CloudAdaptive.good_cons HistoricalPart0146.partOK
  apply CloudAdaptive.good_cons HistoricalPart0147.partOK
  apply CloudAdaptive.good_cons HistoricalPart0148.partOK
  apply CloudAdaptive.good_cons HistoricalPart0149.partOK
  apply CloudAdaptive.good_cons HistoricalPart0150.partOK
  apply CloudAdaptive.good_cons HistoricalPart0151.partOK
  apply CloudAdaptive.good_cons HistoricalPart0152.partOK
  apply CloudAdaptive.good_cons HistoricalPart0153.partOK
  apply CloudAdaptive.good_cons HistoricalPart0154.partOK
  apply CloudAdaptive.good_cons HistoricalPart0155.partOK
  apply CloudAdaptive.good_cons HistoricalPart0156.partOK
  apply CloudAdaptive.good_cons HistoricalPart0157.partOK
  apply CloudAdaptive.good_cons HistoricalPart0158.partOK
  apply CloudAdaptive.good_cons HistoricalPart0159.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0009
