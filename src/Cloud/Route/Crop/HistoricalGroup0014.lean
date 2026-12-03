import Cloud.Route.Crop.HistoricalPart0224
import Cloud.Route.Crop.HistoricalPart0225
import Cloud.Route.Crop.HistoricalPart0226
import Cloud.Route.Crop.HistoricalPart0227
import Cloud.Route.Crop.HistoricalPart0228
import Cloud.Route.Crop.HistoricalPart0229
import Cloud.Route.Crop.HistoricalPart0230
import Cloud.Route.Crop.HistoricalPart0231
import Cloud.Route.Crop.HistoricalPart0232
import Cloud.Route.Crop.HistoricalPart0233
import Cloud.Route.Crop.HistoricalPart0234
import Cloud.Route.Crop.HistoricalPart0235
import Cloud.Route.Crop.HistoricalPart0236
import Cloud.Route.Crop.HistoricalPart0237
import Cloud.Route.Crop.HistoricalPart0238
import Cloud.Route.Crop.HistoricalPart0239
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0014
theorem good : CloudAdaptive.Good mixedView stationaryView [224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239] := by
  apply CloudAdaptive.good_cons HistoricalPart0224.partOK
  apply CloudAdaptive.good_cons HistoricalPart0225.partOK
  apply CloudAdaptive.good_cons HistoricalPart0226.partOK
  apply CloudAdaptive.good_cons HistoricalPart0227.partOK
  apply CloudAdaptive.good_cons HistoricalPart0228.partOK
  apply CloudAdaptive.good_cons HistoricalPart0229.partOK
  apply CloudAdaptive.good_cons HistoricalPart0230.partOK
  apply CloudAdaptive.good_cons HistoricalPart0231.partOK
  apply CloudAdaptive.good_cons HistoricalPart0232.partOK
  apply CloudAdaptive.good_cons HistoricalPart0233.partOK
  apply CloudAdaptive.good_cons HistoricalPart0234.partOK
  apply CloudAdaptive.good_cons HistoricalPart0235.partOK
  apply CloudAdaptive.good_cons HistoricalPart0236.partOK
  apply CloudAdaptive.good_cons HistoricalPart0237.partOK
  apply CloudAdaptive.good_cons HistoricalPart0238.partOK
  apply CloudAdaptive.good_cons HistoricalPart0239.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0014
