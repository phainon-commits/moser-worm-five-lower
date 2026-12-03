import Cloud.Route.Crop.HistoricalPart0416
import Cloud.Route.Crop.HistoricalPart0417
import Cloud.Route.Crop.HistoricalPart0418
import Cloud.Route.Crop.HistoricalPart0419
import Cloud.Route.Crop.HistoricalPart0420
import Cloud.Route.Crop.HistoricalPart0421
import Cloud.Route.Crop.HistoricalPart0422
import Cloud.Route.Crop.HistoricalPart0423
import Cloud.Route.Crop.HistoricalPart0424
import Cloud.Route.Crop.HistoricalPart0425
import Cloud.Route.Crop.HistoricalPart0426
import Cloud.Route.Crop.HistoricalPart0427
import Cloud.Route.Crop.HistoricalPart0428
import Cloud.Route.Crop.HistoricalPart0429
import Cloud.Route.Crop.HistoricalPart0430
import Cloud.Route.Crop.HistoricalPart0431
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0026
theorem good : CloudAdaptive.Good mixedView stationaryView [416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431] := by
  apply CloudAdaptive.good_cons HistoricalPart0416.partOK
  apply CloudAdaptive.good_cons HistoricalPart0417.partOK
  apply CloudAdaptive.good_cons HistoricalPart0418.partOK
  apply CloudAdaptive.good_cons HistoricalPart0419.partOK
  apply CloudAdaptive.good_cons HistoricalPart0420.partOK
  apply CloudAdaptive.good_cons HistoricalPart0421.partOK
  apply CloudAdaptive.good_cons HistoricalPart0422.partOK
  apply CloudAdaptive.good_cons HistoricalPart0423.partOK
  apply CloudAdaptive.good_cons HistoricalPart0424.partOK
  apply CloudAdaptive.good_cons HistoricalPart0425.partOK
  apply CloudAdaptive.good_cons HistoricalPart0426.partOK
  apply CloudAdaptive.good_cons HistoricalPart0427.partOK
  apply CloudAdaptive.good_cons HistoricalPart0428.partOK
  apply CloudAdaptive.good_cons HistoricalPart0429.partOK
  apply CloudAdaptive.good_cons HistoricalPart0430.partOK
  apply CloudAdaptive.good_cons HistoricalPart0431.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0026
