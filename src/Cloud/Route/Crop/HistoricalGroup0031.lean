import Cloud.Route.Crop.HistoricalPart0496
import Cloud.Route.Crop.HistoricalPart0497
import Cloud.Route.Crop.HistoricalPart0498
import Cloud.Route.Crop.HistoricalPart0499
import Cloud.Route.Crop.HistoricalPart0500
import Cloud.Route.Crop.HistoricalPart0501
import Cloud.Route.Crop.HistoricalPart0502
import Cloud.Route.Crop.HistoricalPart0503
import Cloud.Route.Crop.HistoricalPart0504
import Cloud.Route.Crop.HistoricalPart0505
import Cloud.Route.Crop.HistoricalPart0506
import Cloud.Route.Crop.HistoricalPart0507
import Cloud.Route.Crop.HistoricalPart0508
import Cloud.Route.Crop.HistoricalPart0509
import Cloud.Route.Crop.HistoricalPart0510
import Cloud.Route.Crop.HistoricalPart0511
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0031
theorem good : CloudAdaptive.Good mixedView stationaryView [496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511] := by
  apply CloudAdaptive.good_cons HistoricalPart0496.partOK
  apply CloudAdaptive.good_cons HistoricalPart0497.partOK
  apply CloudAdaptive.good_cons HistoricalPart0498.partOK
  apply CloudAdaptive.good_cons HistoricalPart0499.partOK
  apply CloudAdaptive.good_cons HistoricalPart0500.partOK
  apply CloudAdaptive.good_cons HistoricalPart0501.partOK
  apply CloudAdaptive.good_cons HistoricalPart0502.partOK
  apply CloudAdaptive.good_cons HistoricalPart0503.partOK
  apply CloudAdaptive.good_cons HistoricalPart0504.partOK
  apply CloudAdaptive.good_cons HistoricalPart0505.partOK
  apply CloudAdaptive.good_cons HistoricalPart0506.partOK
  apply CloudAdaptive.good_cons HistoricalPart0507.partOK
  apply CloudAdaptive.good_cons HistoricalPart0508.partOK
  apply CloudAdaptive.good_cons HistoricalPart0509.partOK
  apply CloudAdaptive.good_cons HistoricalPart0510.partOK
  apply CloudAdaptive.good_cons HistoricalPart0511.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0031
