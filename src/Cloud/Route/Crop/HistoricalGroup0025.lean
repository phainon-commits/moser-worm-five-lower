import Cloud.Route.Crop.HistoricalPart0400
import Cloud.Route.Crop.HistoricalPart0401
import Cloud.Route.Crop.HistoricalPart0402
import Cloud.Route.Crop.HistoricalPart0403
import Cloud.Route.Crop.HistoricalPart0404
import Cloud.Route.Crop.HistoricalPart0405
import Cloud.Route.Crop.HistoricalPart0406
import Cloud.Route.Crop.HistoricalPart0407
import Cloud.Route.Crop.HistoricalPart0408
import Cloud.Route.Crop.HistoricalPart0409
import Cloud.Route.Crop.HistoricalPart0410
import Cloud.Route.Crop.HistoricalPart0411
import Cloud.Route.Crop.HistoricalPart0412
import Cloud.Route.Crop.HistoricalPart0413
import Cloud.Route.Crop.HistoricalPart0414
import Cloud.Route.Crop.HistoricalPart0415
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0025
theorem good : CloudAdaptive.Good mixedView stationaryView [400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415] := by
  apply CloudAdaptive.good_cons HistoricalPart0400.partOK
  apply CloudAdaptive.good_cons HistoricalPart0401.partOK
  apply CloudAdaptive.good_cons HistoricalPart0402.partOK
  apply CloudAdaptive.good_cons HistoricalPart0403.partOK
  apply CloudAdaptive.good_cons HistoricalPart0404.partOK
  apply CloudAdaptive.good_cons HistoricalPart0405.partOK
  apply CloudAdaptive.good_cons HistoricalPart0406.partOK
  apply CloudAdaptive.good_cons HistoricalPart0407.partOK
  apply CloudAdaptive.good_cons HistoricalPart0408.partOK
  apply CloudAdaptive.good_cons HistoricalPart0409.partOK
  apply CloudAdaptive.good_cons HistoricalPart0410.partOK
  apply CloudAdaptive.good_cons HistoricalPart0411.partOK
  apply CloudAdaptive.good_cons HistoricalPart0412.partOK
  apply CloudAdaptive.good_cons HistoricalPart0413.partOK
  apply CloudAdaptive.good_cons HistoricalPart0414.partOK
  apply CloudAdaptive.good_cons HistoricalPart0415.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0025
