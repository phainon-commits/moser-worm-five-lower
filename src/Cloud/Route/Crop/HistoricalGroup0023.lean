import Cloud.Route.Crop.HistoricalPart0368
import Cloud.Route.Crop.HistoricalPart0369
import Cloud.Route.Crop.HistoricalPart0370
import Cloud.Route.Crop.HistoricalPart0371
import Cloud.Route.Crop.HistoricalPart0372
import Cloud.Route.Crop.HistoricalPart0373
import Cloud.Route.Crop.HistoricalPart0374
import Cloud.Route.Crop.HistoricalPart0375
import Cloud.Route.Crop.HistoricalPart0376
import Cloud.Route.Crop.HistoricalPart0377
import Cloud.Route.Crop.HistoricalPart0378
import Cloud.Route.Crop.HistoricalPart0379
import Cloud.Route.Crop.HistoricalPart0380
import Cloud.Route.Crop.HistoricalPart0381
import Cloud.Route.Crop.HistoricalPart0382
import Cloud.Route.Crop.HistoricalPart0383
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0023
theorem good : CloudAdaptive.Good mixedView stationaryView [368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383] := by
  apply CloudAdaptive.good_cons HistoricalPart0368.partOK
  apply CloudAdaptive.good_cons HistoricalPart0369.partOK
  apply CloudAdaptive.good_cons HistoricalPart0370.partOK
  apply CloudAdaptive.good_cons HistoricalPart0371.partOK
  apply CloudAdaptive.good_cons HistoricalPart0372.partOK
  apply CloudAdaptive.good_cons HistoricalPart0373.partOK
  apply CloudAdaptive.good_cons HistoricalPart0374.partOK
  apply CloudAdaptive.good_cons HistoricalPart0375.partOK
  apply CloudAdaptive.good_cons HistoricalPart0376.partOK
  apply CloudAdaptive.good_cons HistoricalPart0377.partOK
  apply CloudAdaptive.good_cons HistoricalPart0378.partOK
  apply CloudAdaptive.good_cons HistoricalPart0379.partOK
  apply CloudAdaptive.good_cons HistoricalPart0380.partOK
  apply CloudAdaptive.good_cons HistoricalPart0381.partOK
  apply CloudAdaptive.good_cons HistoricalPart0382.partOK
  apply CloudAdaptive.good_cons HistoricalPart0383.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0023
