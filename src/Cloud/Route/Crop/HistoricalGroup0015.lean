import Cloud.Route.Crop.HistoricalPart0240
import Cloud.Route.Crop.HistoricalPart0241
import Cloud.Route.Crop.HistoricalPart0242
import Cloud.Route.Crop.HistoricalPart0243
import Cloud.Route.Crop.HistoricalPart0244
import Cloud.Route.Crop.HistoricalPart0245
import Cloud.Route.Crop.HistoricalPart0246
import Cloud.Route.Crop.HistoricalPart0247
import Cloud.Route.Crop.HistoricalPart0248
import Cloud.Route.Crop.HistoricalPart0249
import Cloud.Route.Crop.HistoricalPart0250
import Cloud.Route.Crop.HistoricalPart0251
import Cloud.Route.Crop.HistoricalPart0252
import Cloud.Route.Crop.HistoricalPart0253
import Cloud.Route.Crop.HistoricalPart0254
import Cloud.Route.Crop.HistoricalPart0255
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0015
theorem good : CloudAdaptive.Good mixedView stationaryView [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := by
  apply CloudAdaptive.good_cons HistoricalPart0240.partOK
  apply CloudAdaptive.good_cons HistoricalPart0241.partOK
  apply CloudAdaptive.good_cons HistoricalPart0242.partOK
  apply CloudAdaptive.good_cons HistoricalPart0243.partOK
  apply CloudAdaptive.good_cons HistoricalPart0244.partOK
  apply CloudAdaptive.good_cons HistoricalPart0245.partOK
  apply CloudAdaptive.good_cons HistoricalPart0246.partOK
  apply CloudAdaptive.good_cons HistoricalPart0247.partOK
  apply CloudAdaptive.good_cons HistoricalPart0248.partOK
  apply CloudAdaptive.good_cons HistoricalPart0249.partOK
  apply CloudAdaptive.good_cons HistoricalPart0250.partOK
  apply CloudAdaptive.good_cons HistoricalPart0251.partOK
  apply CloudAdaptive.good_cons HistoricalPart0252.partOK
  apply CloudAdaptive.good_cons HistoricalPart0253.partOK
  apply CloudAdaptive.good_cons HistoricalPart0254.partOK
  apply CloudAdaptive.good_cons HistoricalPart0255.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0015
