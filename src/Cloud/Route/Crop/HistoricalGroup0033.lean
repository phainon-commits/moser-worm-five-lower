import Cloud.Route.Crop.HistoricalPart0528
import Cloud.Route.Crop.HistoricalPart0529
import Cloud.Route.Crop.HistoricalPart0530
import Cloud.Route.Crop.HistoricalPart0531
import Cloud.Route.Crop.HistoricalPart0532
import Cloud.Route.Crop.HistoricalPart0533
import Cloud.Route.Crop.HistoricalPart0534
import Cloud.Route.Crop.HistoricalPart0535
import Cloud.Route.Crop.HistoricalPart0536
import Cloud.Route.Crop.HistoricalPart0537
import Cloud.Route.Crop.HistoricalPart0538
import Cloud.Route.Crop.HistoricalPart0539
import Cloud.Route.Crop.HistoricalPart0540
import Cloud.Route.Crop.HistoricalPart0541
import Cloud.Route.Crop.HistoricalPart0542
import Cloud.Route.Crop.HistoricalPart0543
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0033
theorem good : CloudAdaptive.Good mixedView stationaryView [528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543] := by
  apply CloudAdaptive.good_cons HistoricalPart0528.partOK
  apply CloudAdaptive.good_cons HistoricalPart0529.partOK
  apply CloudAdaptive.good_cons HistoricalPart0530.partOK
  apply CloudAdaptive.good_cons HistoricalPart0531.partOK
  apply CloudAdaptive.good_cons HistoricalPart0532.partOK
  apply CloudAdaptive.good_cons HistoricalPart0533.partOK
  apply CloudAdaptive.good_cons HistoricalPart0534.partOK
  apply CloudAdaptive.good_cons HistoricalPart0535.partOK
  apply CloudAdaptive.good_cons HistoricalPart0536.partOK
  apply CloudAdaptive.good_cons HistoricalPart0537.partOK
  apply CloudAdaptive.good_cons HistoricalPart0538.partOK
  apply CloudAdaptive.good_cons HistoricalPart0539.partOK
  apply CloudAdaptive.good_cons HistoricalPart0540.partOK
  apply CloudAdaptive.good_cons HistoricalPart0541.partOK
  apply CloudAdaptive.good_cons HistoricalPart0542.partOK
  apply CloudAdaptive.good_cons HistoricalPart0543.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0033
