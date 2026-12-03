import Cloud.Route.Crop.HistoricalPart0832
import Cloud.Route.Crop.HistoricalPart0833
import Cloud.Route.Crop.HistoricalPart0834
import Cloud.Route.Crop.HistoricalPart0835
import Cloud.Route.Crop.HistoricalPart0836
import Cloud.Route.Crop.HistoricalPart0837
import Cloud.Route.Crop.HistoricalPart0838
import Cloud.Route.Crop.HistoricalPart0839
import Cloud.Route.Crop.HistoricalPart0840
import Cloud.Route.Crop.HistoricalPart0841
import Cloud.Route.Crop.HistoricalPart0842
import Cloud.Route.Crop.HistoricalPart0843
import Cloud.Route.Crop.HistoricalPart0844
import Cloud.Route.Crop.HistoricalPart0845
import Cloud.Route.Crop.HistoricalPart0846
import Cloud.Route.Crop.HistoricalPart0847
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0052
theorem good : CloudAdaptive.Good mixedView stationaryView [832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847] := by
  apply CloudAdaptive.good_cons HistoricalPart0832.partOK
  apply CloudAdaptive.good_cons HistoricalPart0833.partOK
  apply CloudAdaptive.good_cons HistoricalPart0834.partOK
  apply CloudAdaptive.good_cons HistoricalPart0835.partOK
  apply CloudAdaptive.good_cons HistoricalPart0836.partOK
  apply CloudAdaptive.good_cons HistoricalPart0837.partOK
  apply CloudAdaptive.good_cons HistoricalPart0838.partOK
  apply CloudAdaptive.good_cons HistoricalPart0839.partOK
  apply CloudAdaptive.good_cons HistoricalPart0840.partOK
  apply CloudAdaptive.good_cons HistoricalPart0841.partOK
  apply CloudAdaptive.good_cons HistoricalPart0842.partOK
  apply CloudAdaptive.good_cons HistoricalPart0843.partOK
  apply CloudAdaptive.good_cons HistoricalPart0844.partOK
  apply CloudAdaptive.good_cons HistoricalPart0845.partOK
  apply CloudAdaptive.good_cons HistoricalPart0846.partOK
  apply CloudAdaptive.good_cons HistoricalPart0847.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0052
