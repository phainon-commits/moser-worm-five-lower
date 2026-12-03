import Cloud.Route.Crop.HistoricalPart0512
import Cloud.Route.Crop.HistoricalPart0513
import Cloud.Route.Crop.HistoricalPart0514
import Cloud.Route.Crop.HistoricalPart0515
import Cloud.Route.Crop.HistoricalPart0516
import Cloud.Route.Crop.HistoricalPart0517
import Cloud.Route.Crop.HistoricalPart0518
import Cloud.Route.Crop.HistoricalPart0519
import Cloud.Route.Crop.HistoricalPart0520
import Cloud.Route.Crop.HistoricalPart0521
import Cloud.Route.Crop.HistoricalPart0522
import Cloud.Route.Crop.HistoricalPart0523
import Cloud.Route.Crop.HistoricalPart0524
import Cloud.Route.Crop.HistoricalPart0525
import Cloud.Route.Crop.HistoricalPart0526
import Cloud.Route.Crop.HistoricalPart0527
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0032
theorem good : CloudAdaptive.Good mixedView stationaryView [512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527] := by
  apply CloudAdaptive.good_cons HistoricalPart0512.partOK
  apply CloudAdaptive.good_cons HistoricalPart0513.partOK
  apply CloudAdaptive.good_cons HistoricalPart0514.partOK
  apply CloudAdaptive.good_cons HistoricalPart0515.partOK
  apply CloudAdaptive.good_cons HistoricalPart0516.partOK
  apply CloudAdaptive.good_cons HistoricalPart0517.partOK
  apply CloudAdaptive.good_cons HistoricalPart0518.partOK
  apply CloudAdaptive.good_cons HistoricalPart0519.partOK
  apply CloudAdaptive.good_cons HistoricalPart0520.partOK
  apply CloudAdaptive.good_cons HistoricalPart0521.partOK
  apply CloudAdaptive.good_cons HistoricalPart0522.partOK
  apply CloudAdaptive.good_cons HistoricalPart0523.partOK
  apply CloudAdaptive.good_cons HistoricalPart0524.partOK
  apply CloudAdaptive.good_cons HistoricalPart0525.partOK
  apply CloudAdaptive.good_cons HistoricalPart0526.partOK
  apply CloudAdaptive.good_cons HistoricalPart0527.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0032
