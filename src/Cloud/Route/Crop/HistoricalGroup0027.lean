import Cloud.Route.Crop.HistoricalPart0432
import Cloud.Route.Crop.HistoricalPart0433
import Cloud.Route.Crop.HistoricalPart0434
import Cloud.Route.Crop.HistoricalPart0435
import Cloud.Route.Crop.HistoricalPart0436
import Cloud.Route.Crop.HistoricalPart0437
import Cloud.Route.Crop.HistoricalPart0438
import Cloud.Route.Crop.HistoricalPart0439
import Cloud.Route.Crop.HistoricalPart0440
import Cloud.Route.Crop.HistoricalPart0441
import Cloud.Route.Crop.HistoricalPart0442
import Cloud.Route.Crop.HistoricalPart0443
import Cloud.Route.Crop.HistoricalPart0444
import Cloud.Route.Crop.HistoricalPart0445
import Cloud.Route.Crop.HistoricalPart0446
import Cloud.Route.Crop.HistoricalPart0447
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0027
theorem good : CloudAdaptive.Good mixedView stationaryView [432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447] := by
  apply CloudAdaptive.good_cons HistoricalPart0432.partOK
  apply CloudAdaptive.good_cons HistoricalPart0433.partOK
  apply CloudAdaptive.good_cons HistoricalPart0434.partOK
  apply CloudAdaptive.good_cons HistoricalPart0435.partOK
  apply CloudAdaptive.good_cons HistoricalPart0436.partOK
  apply CloudAdaptive.good_cons HistoricalPart0437.partOK
  apply CloudAdaptive.good_cons HistoricalPart0438.partOK
  apply CloudAdaptive.good_cons HistoricalPart0439.partOK
  apply CloudAdaptive.good_cons HistoricalPart0440.partOK
  apply CloudAdaptive.good_cons HistoricalPart0441.partOK
  apply CloudAdaptive.good_cons HistoricalPart0442.partOK
  apply CloudAdaptive.good_cons HistoricalPart0443.partOK
  apply CloudAdaptive.good_cons HistoricalPart0444.partOK
  apply CloudAdaptive.good_cons HistoricalPart0445.partOK
  apply CloudAdaptive.good_cons HistoricalPart0446.partOK
  apply CloudAdaptive.good_cons HistoricalPart0447.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0027
