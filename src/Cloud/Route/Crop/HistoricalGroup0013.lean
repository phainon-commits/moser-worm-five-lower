import Cloud.Route.Crop.HistoricalPart0208
import Cloud.Route.Crop.HistoricalPart0209
import Cloud.Route.Crop.HistoricalPart0210
import Cloud.Route.Crop.HistoricalPart0211
import Cloud.Route.Crop.HistoricalPart0212
import Cloud.Route.Crop.HistoricalPart0213
import Cloud.Route.Crop.HistoricalPart0214
import Cloud.Route.Crop.HistoricalPart0215
import Cloud.Route.Crop.HistoricalPart0216
import Cloud.Route.Crop.HistoricalPart0217
import Cloud.Route.Crop.HistoricalPart0218
import Cloud.Route.Crop.HistoricalPart0219
import Cloud.Route.Crop.HistoricalPart0220
import Cloud.Route.Crop.HistoricalPart0221
import Cloud.Route.Crop.HistoricalPart0222
import Cloud.Route.Crop.HistoricalPart0223
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0013
theorem good : CloudAdaptive.Good mixedView stationaryView [208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223] := by
  apply CloudAdaptive.good_cons HistoricalPart0208.partOK
  apply CloudAdaptive.good_cons HistoricalPart0209.partOK
  apply CloudAdaptive.good_cons HistoricalPart0210.partOK
  apply CloudAdaptive.good_cons HistoricalPart0211.partOK
  apply CloudAdaptive.good_cons HistoricalPart0212.partOK
  apply CloudAdaptive.good_cons HistoricalPart0213.partOK
  apply CloudAdaptive.good_cons HistoricalPart0214.partOK
  apply CloudAdaptive.good_cons HistoricalPart0215.partOK
  apply CloudAdaptive.good_cons HistoricalPart0216.partOK
  apply CloudAdaptive.good_cons HistoricalPart0217.partOK
  apply CloudAdaptive.good_cons HistoricalPart0218.partOK
  apply CloudAdaptive.good_cons HistoricalPart0219.partOK
  apply CloudAdaptive.good_cons HistoricalPart0220.partOK
  apply CloudAdaptive.good_cons HistoricalPart0221.partOK
  apply CloudAdaptive.good_cons HistoricalPart0222.partOK
  apply CloudAdaptive.good_cons HistoricalPart0223.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0013
