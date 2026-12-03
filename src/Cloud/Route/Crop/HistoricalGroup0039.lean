import Cloud.Route.Crop.HistoricalPart0624
import Cloud.Route.Crop.HistoricalPart0625
import Cloud.Route.Crop.HistoricalPart0626
import Cloud.Route.Crop.HistoricalPart0627
import Cloud.Route.Crop.HistoricalPart0628
import Cloud.Route.Crop.HistoricalPart0629
import Cloud.Route.Crop.HistoricalPart0630
import Cloud.Route.Crop.HistoricalPart0631
import Cloud.Route.Crop.HistoricalPart0632
import Cloud.Route.Crop.HistoricalPart0633
import Cloud.Route.Crop.HistoricalPart0634
import Cloud.Route.Crop.HistoricalPart0635
import Cloud.Route.Crop.HistoricalPart0636
import Cloud.Route.Crop.HistoricalPart0637
import Cloud.Route.Crop.HistoricalPart0638
import Cloud.Route.Crop.HistoricalPart0639
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0039
theorem good : CloudAdaptive.Good mixedView stationaryView [624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639] := by
  apply CloudAdaptive.good_cons HistoricalPart0624.partOK
  apply CloudAdaptive.good_cons HistoricalPart0625.partOK
  apply CloudAdaptive.good_cons HistoricalPart0626.partOK
  apply CloudAdaptive.good_cons HistoricalPart0627.partOK
  apply CloudAdaptive.good_cons HistoricalPart0628.partOK
  apply CloudAdaptive.good_cons HistoricalPart0629.partOK
  apply CloudAdaptive.good_cons HistoricalPart0630.partOK
  apply CloudAdaptive.good_cons HistoricalPart0631.partOK
  apply CloudAdaptive.good_cons HistoricalPart0632.partOK
  apply CloudAdaptive.good_cons HistoricalPart0633.partOK
  apply CloudAdaptive.good_cons HistoricalPart0634.partOK
  apply CloudAdaptive.good_cons HistoricalPart0635.partOK
  apply CloudAdaptive.good_cons HistoricalPart0636.partOK
  apply CloudAdaptive.good_cons HistoricalPart0637.partOK
  apply CloudAdaptive.good_cons HistoricalPart0638.partOK
  apply CloudAdaptive.good_cons HistoricalPart0639.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0039
