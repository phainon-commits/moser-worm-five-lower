import Cloud.Route.Crop.HistoricalPart0704
import Cloud.Route.Crop.HistoricalPart0705
import Cloud.Route.Crop.HistoricalPart0706
import Cloud.Route.Crop.HistoricalPart0707
import Cloud.Route.Crop.HistoricalPart0708
import Cloud.Route.Crop.HistoricalPart0709
import Cloud.Route.Crop.HistoricalPart0710
import Cloud.Route.Crop.HistoricalPart0711
import Cloud.Route.Crop.HistoricalPart0712
import Cloud.Route.Crop.HistoricalPart0713
import Cloud.Route.Crop.HistoricalPart0714
import Cloud.Route.Crop.HistoricalPart0715
import Cloud.Route.Crop.HistoricalPart0716
import Cloud.Route.Crop.HistoricalPart0717
import Cloud.Route.Crop.HistoricalPart0718
import Cloud.Route.Crop.HistoricalPart0719
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0044
theorem good : CloudAdaptive.Good mixedView stationaryView [704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719] := by
  apply CloudAdaptive.good_cons HistoricalPart0704.partOK
  apply CloudAdaptive.good_cons HistoricalPart0705.partOK
  apply CloudAdaptive.good_cons HistoricalPart0706.partOK
  apply CloudAdaptive.good_cons HistoricalPart0707.partOK
  apply CloudAdaptive.good_cons HistoricalPart0708.partOK
  apply CloudAdaptive.good_cons HistoricalPart0709.partOK
  apply CloudAdaptive.good_cons HistoricalPart0710.partOK
  apply CloudAdaptive.good_cons HistoricalPart0711.partOK
  apply CloudAdaptive.good_cons HistoricalPart0712.partOK
  apply CloudAdaptive.good_cons HistoricalPart0713.partOK
  apply CloudAdaptive.good_cons HistoricalPart0714.partOK
  apply CloudAdaptive.good_cons HistoricalPart0715.partOK
  apply CloudAdaptive.good_cons HistoricalPart0716.partOK
  apply CloudAdaptive.good_cons HistoricalPart0717.partOK
  apply CloudAdaptive.good_cons HistoricalPart0718.partOK
  apply CloudAdaptive.good_cons HistoricalPart0719.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0044
