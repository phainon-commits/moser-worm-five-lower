import Cloud.Route.Crop.HistoricalPart0320
import Cloud.Route.Crop.HistoricalPart0321
import Cloud.Route.Crop.HistoricalPart0322
import Cloud.Route.Crop.HistoricalPart0323
import Cloud.Route.Crop.HistoricalPart0324
import Cloud.Route.Crop.HistoricalPart0325
import Cloud.Route.Crop.HistoricalPart0326
import Cloud.Route.Crop.HistoricalPart0327
import Cloud.Route.Crop.HistoricalPart0328
import Cloud.Route.Crop.HistoricalPart0329
import Cloud.Route.Crop.HistoricalPart0330
import Cloud.Route.Crop.HistoricalPart0331
import Cloud.Route.Crop.HistoricalPart0332
import Cloud.Route.Crop.HistoricalPart0333
import Cloud.Route.Crop.HistoricalPart0334
import Cloud.Route.Crop.HistoricalPart0335
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0020
theorem good : CloudAdaptive.Good mixedView stationaryView [320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335] := by
  apply CloudAdaptive.good_cons HistoricalPart0320.partOK
  apply CloudAdaptive.good_cons HistoricalPart0321.partOK
  apply CloudAdaptive.good_cons HistoricalPart0322.partOK
  apply CloudAdaptive.good_cons HistoricalPart0323.partOK
  apply CloudAdaptive.good_cons HistoricalPart0324.partOK
  apply CloudAdaptive.good_cons HistoricalPart0325.partOK
  apply CloudAdaptive.good_cons HistoricalPart0326.partOK
  apply CloudAdaptive.good_cons HistoricalPart0327.partOK
  apply CloudAdaptive.good_cons HistoricalPart0328.partOK
  apply CloudAdaptive.good_cons HistoricalPart0329.partOK
  apply CloudAdaptive.good_cons HistoricalPart0330.partOK
  apply CloudAdaptive.good_cons HistoricalPart0331.partOK
  apply CloudAdaptive.good_cons HistoricalPart0332.partOK
  apply CloudAdaptive.good_cons HistoricalPart0333.partOK
  apply CloudAdaptive.good_cons HistoricalPart0334.partOK
  apply CloudAdaptive.good_cons HistoricalPart0335.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0020
