import Cloud.Route.Crop.HistoricalPart0384
import Cloud.Route.Crop.HistoricalPart0385
import Cloud.Route.Crop.HistoricalPart0386
import Cloud.Route.Crop.HistoricalPart0387
import Cloud.Route.Crop.HistoricalPart0388
import Cloud.Route.Crop.HistoricalPart0389
import Cloud.Route.Crop.HistoricalPart0390
import Cloud.Route.Crop.HistoricalPart0391
import Cloud.Route.Crop.HistoricalPart0392
import Cloud.Route.Crop.HistoricalPart0393
import Cloud.Route.Crop.HistoricalPart0394
import Cloud.Route.Crop.HistoricalPart0395
import Cloud.Route.Crop.HistoricalPart0396
import Cloud.Route.Crop.HistoricalPart0397
import Cloud.Route.Crop.HistoricalPart0398
import Cloud.Route.Crop.HistoricalPart0399
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0024
theorem good : CloudAdaptive.Good mixedView stationaryView [384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399] := by
  apply CloudAdaptive.good_cons HistoricalPart0384.partOK
  apply CloudAdaptive.good_cons HistoricalPart0385.partOK
  apply CloudAdaptive.good_cons HistoricalPart0386.partOK
  apply CloudAdaptive.good_cons HistoricalPart0387.partOK
  apply CloudAdaptive.good_cons HistoricalPart0388.partOK
  apply CloudAdaptive.good_cons HistoricalPart0389.partOK
  apply CloudAdaptive.good_cons HistoricalPart0390.partOK
  apply CloudAdaptive.good_cons HistoricalPart0391.partOK
  apply CloudAdaptive.good_cons HistoricalPart0392.partOK
  apply CloudAdaptive.good_cons HistoricalPart0393.partOK
  apply CloudAdaptive.good_cons HistoricalPart0394.partOK
  apply CloudAdaptive.good_cons HistoricalPart0395.partOK
  apply CloudAdaptive.good_cons HistoricalPart0396.partOK
  apply CloudAdaptive.good_cons HistoricalPart0397.partOK
  apply CloudAdaptive.good_cons HistoricalPart0398.partOK
  apply CloudAdaptive.good_cons HistoricalPart0399.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0024
