import Cloud.Route.Crop.HistoricalPart0640
import Cloud.Route.Crop.HistoricalPart0641
import Cloud.Route.Crop.HistoricalPart0642
import Cloud.Route.Crop.HistoricalPart0643
import Cloud.Route.Crop.HistoricalPart0644
import Cloud.Route.Crop.HistoricalPart0645
import Cloud.Route.Crop.HistoricalPart0646
import Cloud.Route.Crop.HistoricalPart0647
import Cloud.Route.Crop.HistoricalPart0648
import Cloud.Route.Crop.HistoricalPart0649
import Cloud.Route.Crop.HistoricalPart0650
import Cloud.Route.Crop.HistoricalPart0651
import Cloud.Route.Crop.HistoricalPart0652
import Cloud.Route.Crop.HistoricalPart0653
import Cloud.Route.Crop.HistoricalPart0654
import Cloud.Route.Crop.HistoricalPart0655
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0040
theorem good : CloudAdaptive.Good mixedView stationaryView [640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655] := by
  apply CloudAdaptive.good_cons HistoricalPart0640.partOK
  apply CloudAdaptive.good_cons HistoricalPart0641.partOK
  apply CloudAdaptive.good_cons HistoricalPart0642.partOK
  apply CloudAdaptive.good_cons HistoricalPart0643.partOK
  apply CloudAdaptive.good_cons HistoricalPart0644.partOK
  apply CloudAdaptive.good_cons HistoricalPart0645.partOK
  apply CloudAdaptive.good_cons HistoricalPart0646.partOK
  apply CloudAdaptive.good_cons HistoricalPart0647.partOK
  apply CloudAdaptive.good_cons HistoricalPart0648.partOK
  apply CloudAdaptive.good_cons HistoricalPart0649.partOK
  apply CloudAdaptive.good_cons HistoricalPart0650.partOK
  apply CloudAdaptive.good_cons HistoricalPart0651.partOK
  apply CloudAdaptive.good_cons HistoricalPart0652.partOK
  apply CloudAdaptive.good_cons HistoricalPart0653.partOK
  apply CloudAdaptive.good_cons HistoricalPart0654.partOK
  apply CloudAdaptive.good_cons HistoricalPart0655.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0040
