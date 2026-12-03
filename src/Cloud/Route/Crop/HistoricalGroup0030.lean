import Cloud.Route.Crop.HistoricalPart0480
import Cloud.Route.Crop.HistoricalPart0481
import Cloud.Route.Crop.HistoricalPart0482
import Cloud.Route.Crop.HistoricalPart0483
import Cloud.Route.Crop.HistoricalPart0484
import Cloud.Route.Crop.HistoricalPart0485
import Cloud.Route.Crop.HistoricalPart0486
import Cloud.Route.Crop.HistoricalPart0487
import Cloud.Route.Crop.HistoricalPart0488
import Cloud.Route.Crop.HistoricalPart0489
import Cloud.Route.Crop.HistoricalPart0490
import Cloud.Route.Crop.HistoricalPart0491
import Cloud.Route.Crop.HistoricalPart0492
import Cloud.Route.Crop.HistoricalPart0493
import Cloud.Route.Crop.HistoricalPart0494
import Cloud.Route.Crop.HistoricalPart0495
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0030
theorem good : CloudAdaptive.Good mixedView stationaryView [480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495] := by
  apply CloudAdaptive.good_cons HistoricalPart0480.partOK
  apply CloudAdaptive.good_cons HistoricalPart0481.partOK
  apply CloudAdaptive.good_cons HistoricalPart0482.partOK
  apply CloudAdaptive.good_cons HistoricalPart0483.partOK
  apply CloudAdaptive.good_cons HistoricalPart0484.partOK
  apply CloudAdaptive.good_cons HistoricalPart0485.partOK
  apply CloudAdaptive.good_cons HistoricalPart0486.partOK
  apply CloudAdaptive.good_cons HistoricalPart0487.partOK
  apply CloudAdaptive.good_cons HistoricalPart0488.partOK
  apply CloudAdaptive.good_cons HistoricalPart0489.partOK
  apply CloudAdaptive.good_cons HistoricalPart0490.partOK
  apply CloudAdaptive.good_cons HistoricalPart0491.partOK
  apply CloudAdaptive.good_cons HistoricalPart0492.partOK
  apply CloudAdaptive.good_cons HistoricalPart0493.partOK
  apply CloudAdaptive.good_cons HistoricalPart0494.partOK
  apply CloudAdaptive.good_cons HistoricalPart0495.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0030
