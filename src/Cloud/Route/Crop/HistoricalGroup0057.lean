import Cloud.Route.Crop.HistoricalPart0912
import Cloud.Route.Crop.HistoricalPart0913
import Cloud.Route.Crop.HistoricalPart0914
import Cloud.Route.Crop.HistoricalPart0915
import Cloud.Route.Crop.HistoricalPart0916
import Cloud.Route.Crop.HistoricalPart0917
import Cloud.Route.Crop.HistoricalPart0918
import Cloud.Route.Crop.HistoricalPart0919
import Cloud.Route.Crop.HistoricalPart0920
import Cloud.Route.Crop.HistoricalPart0921
import Cloud.Route.Crop.HistoricalPart0922
import Cloud.Route.Crop.HistoricalPart0923
import Cloud.Route.Crop.HistoricalPart0924
import Cloud.Route.Crop.HistoricalPart0925
import Cloud.Route.Crop.HistoricalPart0926
import Cloud.Route.Crop.HistoricalPart0927
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0057
theorem good : CloudAdaptive.Good mixedView stationaryView [912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927] := by
  apply CloudAdaptive.good_cons HistoricalPart0912.partOK
  apply CloudAdaptive.good_cons HistoricalPart0913.partOK
  apply CloudAdaptive.good_cons HistoricalPart0914.partOK
  apply CloudAdaptive.good_cons HistoricalPart0915.partOK
  apply CloudAdaptive.good_cons HistoricalPart0916.partOK
  apply CloudAdaptive.good_cons HistoricalPart0917.partOK
  apply CloudAdaptive.good_cons HistoricalPart0918.partOK
  apply CloudAdaptive.good_cons HistoricalPart0919.partOK
  apply CloudAdaptive.good_cons HistoricalPart0920.partOK
  apply CloudAdaptive.good_cons HistoricalPart0921.partOK
  apply CloudAdaptive.good_cons HistoricalPart0922.partOK
  apply CloudAdaptive.good_cons HistoricalPart0923.partOK
  apply CloudAdaptive.good_cons HistoricalPart0924.partOK
  apply CloudAdaptive.good_cons HistoricalPart0925.partOK
  apply CloudAdaptive.good_cons HistoricalPart0926.partOK
  apply CloudAdaptive.good_cons HistoricalPart0927.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0057
