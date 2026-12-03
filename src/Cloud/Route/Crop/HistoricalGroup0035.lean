import Cloud.Route.Crop.HistoricalPart0560
import Cloud.Route.Crop.HistoricalPart0561
import Cloud.Route.Crop.HistoricalPart0562
import Cloud.Route.Crop.HistoricalPart0563
import Cloud.Route.Crop.HistoricalPart0564
import Cloud.Route.Crop.HistoricalPart0565
import Cloud.Route.Crop.HistoricalPart0566
import Cloud.Route.Crop.HistoricalPart0567
import Cloud.Route.Crop.HistoricalPart0568
import Cloud.Route.Crop.HistoricalPart0569
import Cloud.Route.Crop.HistoricalPart0570
import Cloud.Route.Crop.HistoricalPart0571
import Cloud.Route.Crop.HistoricalPart0572
import Cloud.Route.Crop.HistoricalPart0573
import Cloud.Route.Crop.HistoricalPart0574
import Cloud.Route.Crop.HistoricalPart0575
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0035
theorem good : CloudAdaptive.Good mixedView stationaryView [560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575] := by
  apply CloudAdaptive.good_cons HistoricalPart0560.partOK
  apply CloudAdaptive.good_cons HistoricalPart0561.partOK
  apply CloudAdaptive.good_cons HistoricalPart0562.partOK
  apply CloudAdaptive.good_cons HistoricalPart0563.partOK
  apply CloudAdaptive.good_cons HistoricalPart0564.partOK
  apply CloudAdaptive.good_cons HistoricalPart0565.partOK
  apply CloudAdaptive.good_cons HistoricalPart0566.partOK
  apply CloudAdaptive.good_cons HistoricalPart0567.partOK
  apply CloudAdaptive.good_cons HistoricalPart0568.partOK
  apply CloudAdaptive.good_cons HistoricalPart0569.partOK
  apply CloudAdaptive.good_cons HistoricalPart0570.partOK
  apply CloudAdaptive.good_cons HistoricalPart0571.partOK
  apply CloudAdaptive.good_cons HistoricalPart0572.partOK
  apply CloudAdaptive.good_cons HistoricalPart0573.partOK
  apply CloudAdaptive.good_cons HistoricalPart0574.partOK
  apply CloudAdaptive.good_cons HistoricalPart0575.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0035
