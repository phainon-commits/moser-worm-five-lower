import Cloud.Route.Crop.HistoricalPart0448
import Cloud.Route.Crop.HistoricalPart0449
import Cloud.Route.Crop.HistoricalPart0450
import Cloud.Route.Crop.HistoricalPart0451
import Cloud.Route.Crop.HistoricalPart0452
import Cloud.Route.Crop.HistoricalPart0453
import Cloud.Route.Crop.HistoricalPart0454
import Cloud.Route.Crop.HistoricalPart0455
import Cloud.Route.Crop.HistoricalPart0456
import Cloud.Route.Crop.HistoricalPart0457
import Cloud.Route.Crop.HistoricalPart0458
import Cloud.Route.Crop.HistoricalPart0459
import Cloud.Route.Crop.HistoricalPart0460
import Cloud.Route.Crop.HistoricalPart0461
import Cloud.Route.Crop.HistoricalPart0462
import Cloud.Route.Crop.HistoricalPart0463
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0028
theorem good : CloudAdaptive.Good mixedView stationaryView [448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463] := by
  apply CloudAdaptive.good_cons HistoricalPart0448.partOK
  apply CloudAdaptive.good_cons HistoricalPart0449.partOK
  apply CloudAdaptive.good_cons HistoricalPart0450.partOK
  apply CloudAdaptive.good_cons HistoricalPart0451.partOK
  apply CloudAdaptive.good_cons HistoricalPart0452.partOK
  apply CloudAdaptive.good_cons HistoricalPart0453.partOK
  apply CloudAdaptive.good_cons HistoricalPart0454.partOK
  apply CloudAdaptive.good_cons HistoricalPart0455.partOK
  apply CloudAdaptive.good_cons HistoricalPart0456.partOK
  apply CloudAdaptive.good_cons HistoricalPart0457.partOK
  apply CloudAdaptive.good_cons HistoricalPart0458.partOK
  apply CloudAdaptive.good_cons HistoricalPart0459.partOK
  apply CloudAdaptive.good_cons HistoricalPart0460.partOK
  apply CloudAdaptive.good_cons HistoricalPart0461.partOK
  apply CloudAdaptive.good_cons HistoricalPart0462.partOK
  apply CloudAdaptive.good_cons HistoricalPart0463.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0028
