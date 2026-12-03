import Cloud.Route.Crop.HistoricalPart0288
import Cloud.Route.Crop.HistoricalPart0289
import Cloud.Route.Crop.HistoricalPart0290
import Cloud.Route.Crop.HistoricalPart0291
import Cloud.Route.Crop.HistoricalPart0292
import Cloud.Route.Crop.HistoricalPart0293
import Cloud.Route.Crop.HistoricalPart0294
import Cloud.Route.Crop.HistoricalPart0295
import Cloud.Route.Crop.HistoricalPart0296
import Cloud.Route.Crop.HistoricalPart0297
import Cloud.Route.Crop.HistoricalPart0298
import Cloud.Route.Crop.HistoricalPart0299
import Cloud.Route.Crop.HistoricalPart0300
import Cloud.Route.Crop.HistoricalPart0301
import Cloud.Route.Crop.HistoricalPart0302
import Cloud.Route.Crop.HistoricalPart0303
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0018
theorem good : CloudAdaptive.Good mixedView stationaryView [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303] := by
  apply CloudAdaptive.good_cons HistoricalPart0288.partOK
  apply CloudAdaptive.good_cons HistoricalPart0289.partOK
  apply CloudAdaptive.good_cons HistoricalPart0290.partOK
  apply CloudAdaptive.good_cons HistoricalPart0291.partOK
  apply CloudAdaptive.good_cons HistoricalPart0292.partOK
  apply CloudAdaptive.good_cons HistoricalPart0293.partOK
  apply CloudAdaptive.good_cons HistoricalPart0294.partOK
  apply CloudAdaptive.good_cons HistoricalPart0295.partOK
  apply CloudAdaptive.good_cons HistoricalPart0296.partOK
  apply CloudAdaptive.good_cons HistoricalPart0297.partOK
  apply CloudAdaptive.good_cons HistoricalPart0298.partOK
  apply CloudAdaptive.good_cons HistoricalPart0299.partOK
  apply CloudAdaptive.good_cons HistoricalPart0300.partOK
  apply CloudAdaptive.good_cons HistoricalPart0301.partOK
  apply CloudAdaptive.good_cons HistoricalPart0302.partOK
  apply CloudAdaptive.good_cons HistoricalPart0303.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0018
