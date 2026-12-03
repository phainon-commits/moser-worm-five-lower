import Cloud.Route.Crop.HistoricalPart0928
import Cloud.Route.Crop.HistoricalPart0929
import Cloud.Route.Crop.HistoricalPart0930
import Cloud.Route.Crop.HistoricalPart0931
import Cloud.Route.Crop.HistoricalPart0932
import Cloud.Route.Crop.HistoricalPart0933
import Cloud.Route.Crop.HistoricalPart0934
import Cloud.Route.Crop.HistoricalPart0935
import Cloud.Route.Crop.HistoricalPart0936
import Cloud.Route.Crop.HistoricalPart0937
import Cloud.Route.Crop.HistoricalPart0938
import Cloud.Route.Crop.HistoricalPart0939
import Cloud.Route.Crop.HistoricalPart0940
import Cloud.Route.Crop.HistoricalPart0941
import Cloud.Route.Crop.HistoricalPart0942
import Cloud.Route.Crop.HistoricalPart0943
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0058
theorem good : CloudAdaptive.Good mixedView stationaryView [928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943] := by
  apply CloudAdaptive.good_cons HistoricalPart0928.partOK
  apply CloudAdaptive.good_cons HistoricalPart0929.partOK
  apply CloudAdaptive.good_cons HistoricalPart0930.partOK
  apply CloudAdaptive.good_cons HistoricalPart0931.partOK
  apply CloudAdaptive.good_cons HistoricalPart0932.partOK
  apply CloudAdaptive.good_cons HistoricalPart0933.partOK
  apply CloudAdaptive.good_cons HistoricalPart0934.partOK
  apply CloudAdaptive.good_cons HistoricalPart0935.partOK
  apply CloudAdaptive.good_cons HistoricalPart0936.partOK
  apply CloudAdaptive.good_cons HistoricalPart0937.partOK
  apply CloudAdaptive.good_cons HistoricalPart0938.partOK
  apply CloudAdaptive.good_cons HistoricalPart0939.partOK
  apply CloudAdaptive.good_cons HistoricalPart0940.partOK
  apply CloudAdaptive.good_cons HistoricalPart0941.partOK
  apply CloudAdaptive.good_cons HistoricalPart0942.partOK
  apply CloudAdaptive.good_cons HistoricalPart0943.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0058
