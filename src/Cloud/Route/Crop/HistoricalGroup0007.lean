import Cloud.Route.Crop.HistoricalPart0112
import Cloud.Route.Crop.HistoricalPart0113
import Cloud.Route.Crop.HistoricalPart0114
import Cloud.Route.Crop.HistoricalPart0115
import Cloud.Route.Crop.HistoricalPart0116
import Cloud.Route.Crop.HistoricalPart0117
import Cloud.Route.Crop.HistoricalPart0118
import Cloud.Route.Crop.HistoricalPart0119
import Cloud.Route.Crop.HistoricalPart0120
import Cloud.Route.Crop.HistoricalPart0121
import Cloud.Route.Crop.HistoricalPart0122
import Cloud.Route.Crop.HistoricalPart0123
import Cloud.Route.Crop.HistoricalPart0124
import Cloud.Route.Crop.HistoricalPart0125
import Cloud.Route.Crop.HistoricalPart0126
import Cloud.Route.Crop.HistoricalPart0127
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0007
theorem good : CloudAdaptive.Good mixedView stationaryView [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127] := by
  apply CloudAdaptive.good_cons HistoricalPart0112.partOK
  apply CloudAdaptive.good_cons HistoricalPart0113.partOK
  apply CloudAdaptive.good_cons HistoricalPart0114.partOK
  apply CloudAdaptive.good_cons HistoricalPart0115.partOK
  apply CloudAdaptive.good_cons HistoricalPart0116.partOK
  apply CloudAdaptive.good_cons HistoricalPart0117.partOK
  apply CloudAdaptive.good_cons HistoricalPart0118.partOK
  apply CloudAdaptive.good_cons HistoricalPart0119.partOK
  apply CloudAdaptive.good_cons HistoricalPart0120.partOK
  apply CloudAdaptive.good_cons HistoricalPart0121.partOK
  apply CloudAdaptive.good_cons HistoricalPart0122.partOK
  apply CloudAdaptive.good_cons HistoricalPart0123.partOK
  apply CloudAdaptive.good_cons HistoricalPart0124.partOK
  apply CloudAdaptive.good_cons HistoricalPart0125.partOK
  apply CloudAdaptive.good_cons HistoricalPart0126.partOK
  apply CloudAdaptive.good_cons HistoricalPart0127.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0007
