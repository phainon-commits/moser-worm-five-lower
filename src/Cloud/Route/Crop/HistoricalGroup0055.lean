import Cloud.Route.Crop.HistoricalPart0880
import Cloud.Route.Crop.HistoricalPart0881
import Cloud.Route.Crop.HistoricalPart0882
import Cloud.Route.Crop.HistoricalPart0883
import Cloud.Route.Crop.HistoricalPart0884
import Cloud.Route.Crop.HistoricalPart0885
import Cloud.Route.Crop.HistoricalPart0886
import Cloud.Route.Crop.HistoricalPart0887
import Cloud.Route.Crop.HistoricalPart0888
import Cloud.Route.Crop.HistoricalPart0889
import Cloud.Route.Crop.HistoricalPart0890
import Cloud.Route.Crop.HistoricalPart0891
import Cloud.Route.Crop.HistoricalPart0892
import Cloud.Route.Crop.HistoricalPart0893
import Cloud.Route.Crop.HistoricalPart0894
import Cloud.Route.Crop.HistoricalPart0895
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0055
theorem good : CloudAdaptive.Good mixedView stationaryView [880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895] := by
  apply CloudAdaptive.good_cons HistoricalPart0880.partOK
  apply CloudAdaptive.good_cons HistoricalPart0881.partOK
  apply CloudAdaptive.good_cons HistoricalPart0882.partOK
  apply CloudAdaptive.good_cons HistoricalPart0883.partOK
  apply CloudAdaptive.good_cons HistoricalPart0884.partOK
  apply CloudAdaptive.good_cons HistoricalPart0885.partOK
  apply CloudAdaptive.good_cons HistoricalPart0886.partOK
  apply CloudAdaptive.good_cons HistoricalPart0887.partOK
  apply CloudAdaptive.good_cons HistoricalPart0888.partOK
  apply CloudAdaptive.good_cons HistoricalPart0889.partOK
  apply CloudAdaptive.good_cons HistoricalPart0890.partOK
  apply CloudAdaptive.good_cons HistoricalPart0891.partOK
  apply CloudAdaptive.good_cons HistoricalPart0892.partOK
  apply CloudAdaptive.good_cons HistoricalPart0893.partOK
  apply CloudAdaptive.good_cons HistoricalPart0894.partOK
  apply CloudAdaptive.good_cons HistoricalPart0895.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0055
