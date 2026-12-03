import Cloud.Route.Crop.HistoricalPart0272
import Cloud.Route.Crop.HistoricalPart0273
import Cloud.Route.Crop.HistoricalPart0274
import Cloud.Route.Crop.HistoricalPart0275
import Cloud.Route.Crop.HistoricalPart0276
import Cloud.Route.Crop.HistoricalPart0277
import Cloud.Route.Crop.HistoricalPart0278
import Cloud.Route.Crop.HistoricalPart0279
import Cloud.Route.Crop.HistoricalPart0280
import Cloud.Route.Crop.HistoricalPart0281
import Cloud.Route.Crop.HistoricalPart0282
import Cloud.Route.Crop.HistoricalPart0283
import Cloud.Route.Crop.HistoricalPart0284
import Cloud.Route.Crop.HistoricalPart0285
import Cloud.Route.Crop.HistoricalPart0286
import Cloud.Route.Crop.HistoricalPart0287
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0017
theorem good : CloudAdaptive.Good mixedView stationaryView [272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287] := by
  apply CloudAdaptive.good_cons HistoricalPart0272.partOK
  apply CloudAdaptive.good_cons HistoricalPart0273.partOK
  apply CloudAdaptive.good_cons HistoricalPart0274.partOK
  apply CloudAdaptive.good_cons HistoricalPart0275.partOK
  apply CloudAdaptive.good_cons HistoricalPart0276.partOK
  apply CloudAdaptive.good_cons HistoricalPart0277.partOK
  apply CloudAdaptive.good_cons HistoricalPart0278.partOK
  apply CloudAdaptive.good_cons HistoricalPart0279.partOK
  apply CloudAdaptive.good_cons HistoricalPart0280.partOK
  apply CloudAdaptive.good_cons HistoricalPart0281.partOK
  apply CloudAdaptive.good_cons HistoricalPart0282.partOK
  apply CloudAdaptive.good_cons HistoricalPart0283.partOK
  apply CloudAdaptive.good_cons HistoricalPart0284.partOK
  apply CloudAdaptive.good_cons HistoricalPart0285.partOK
  apply CloudAdaptive.good_cons HistoricalPart0286.partOK
  apply CloudAdaptive.good_cons HistoricalPart0287.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0017
