import Cloud.Route.Crop.HistoricalPart0256
import Cloud.Route.Crop.HistoricalPart0257
import Cloud.Route.Crop.HistoricalPart0258
import Cloud.Route.Crop.HistoricalPart0259
import Cloud.Route.Crop.HistoricalPart0260
import Cloud.Route.Crop.HistoricalPart0261
import Cloud.Route.Crop.HistoricalPart0262
import Cloud.Route.Crop.HistoricalPart0263
import Cloud.Route.Crop.HistoricalPart0264
import Cloud.Route.Crop.HistoricalPart0265
import Cloud.Route.Crop.HistoricalPart0266
import Cloud.Route.Crop.HistoricalPart0267
import Cloud.Route.Crop.HistoricalPart0268
import Cloud.Route.Crop.HistoricalPart0269
import Cloud.Route.Crop.HashPart0270
import Cloud.Route.Crop.HistoricalPart0271
open WormCoverage.Historical.Upstream
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashHistoricalGroup0016
theorem good : CloudAdaptive.Good mixedView stationaryView [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271] := by
  apply CloudAdaptive.good_cons HistoricalPart0256.partOK
  apply CloudAdaptive.good_cons HistoricalPart0257.partOK
  apply CloudAdaptive.good_cons HistoricalPart0258.partOK
  apply CloudAdaptive.good_cons HistoricalPart0259.partOK
  apply CloudAdaptive.good_cons HistoricalPart0260.partOK
  apply CloudAdaptive.good_cons HistoricalPart0261.partOK
  apply CloudAdaptive.good_cons HistoricalPart0262.partOK
  apply CloudAdaptive.good_cons HistoricalPart0263.partOK
  apply CloudAdaptive.good_cons HistoricalPart0264.partOK
  apply CloudAdaptive.good_cons HistoricalPart0265.partOK
  apply CloudAdaptive.good_cons HistoricalPart0266.partOK
  apply CloudAdaptive.good_cons HistoricalPart0267.partOK
  apply CloudAdaptive.good_cons HistoricalPart0268.partOK
  apply CloudAdaptive.good_cons HistoricalPart0269.partOK
  apply CloudAdaptive.good_cons HashPart0270.partOK
  apply CloudAdaptive.good_cons HistoricalPart0271.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HashHistoricalGroup0016
