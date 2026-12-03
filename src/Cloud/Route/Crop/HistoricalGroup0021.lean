import Cloud.Route.Crop.HistoricalPart0336
import Cloud.Route.Crop.HistoricalPart0337
import Cloud.Route.Crop.HistoricalPart0338
import Cloud.Route.Crop.HistoricalPart0339
import Cloud.Route.Crop.HistoricalPart0340
import Cloud.Route.Crop.HistoricalPart0341
import Cloud.Route.Crop.HistoricalPart0342
import Cloud.Route.Crop.HistoricalPart0343
import Cloud.Route.Crop.HistoricalPart0344
import Cloud.Route.Crop.HistoricalPart0345
import Cloud.Route.Crop.HistoricalPart0346
import Cloud.Route.Crop.HistoricalPart0347
import Cloud.Route.Crop.HistoricalPart0348
import Cloud.Route.Crop.HistoricalPart0349
import Cloud.Route.Crop.HistoricalPart0350
import Cloud.Route.Crop.HistoricalPart0351
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0021
theorem good : CloudAdaptive.Good mixedView stationaryView [336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351] := by
  apply CloudAdaptive.good_cons HistoricalPart0336.partOK
  apply CloudAdaptive.good_cons HistoricalPart0337.partOK
  apply CloudAdaptive.good_cons HistoricalPart0338.partOK
  apply CloudAdaptive.good_cons HistoricalPart0339.partOK
  apply CloudAdaptive.good_cons HistoricalPart0340.partOK
  apply CloudAdaptive.good_cons HistoricalPart0341.partOK
  apply CloudAdaptive.good_cons HistoricalPart0342.partOK
  apply CloudAdaptive.good_cons HistoricalPart0343.partOK
  apply CloudAdaptive.good_cons HistoricalPart0344.partOK
  apply CloudAdaptive.good_cons HistoricalPart0345.partOK
  apply CloudAdaptive.good_cons HistoricalPart0346.partOK
  apply CloudAdaptive.good_cons HistoricalPart0347.partOK
  apply CloudAdaptive.good_cons HistoricalPart0348.partOK
  apply CloudAdaptive.good_cons HistoricalPart0349.partOK
  apply CloudAdaptive.good_cons HistoricalPart0350.partOK
  apply CloudAdaptive.good_cons HistoricalPart0351.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0021
