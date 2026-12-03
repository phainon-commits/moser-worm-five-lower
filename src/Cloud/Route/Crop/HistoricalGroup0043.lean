import Cloud.Route.Crop.HistoricalPart0688
import Cloud.Route.Crop.HistoricalPart0689
import Cloud.Route.Crop.HistoricalPart0690
import Cloud.Route.Crop.HistoricalPart0691
import Cloud.Route.Crop.HistoricalPart0692
import Cloud.Route.Crop.HistoricalPart0693
import Cloud.Route.Crop.HistoricalPart0694
import Cloud.Route.Crop.HistoricalPart0695
import Cloud.Route.Crop.HistoricalPart0696
import Cloud.Route.Crop.HistoricalPart0697
import Cloud.Route.Crop.HistoricalPart0698
import Cloud.Route.Crop.HistoricalPart0699
import Cloud.Route.Crop.HistoricalPart0700
import Cloud.Route.Crop.HistoricalPart0701
import Cloud.Route.Crop.HistoricalPart0702
import Cloud.Route.Crop.HistoricalPart0703
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0043
theorem good : CloudAdaptive.Good mixedView stationaryView [688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703] := by
  apply CloudAdaptive.good_cons HistoricalPart0688.partOK
  apply CloudAdaptive.good_cons HistoricalPart0689.partOK
  apply CloudAdaptive.good_cons HistoricalPart0690.partOK
  apply CloudAdaptive.good_cons HistoricalPart0691.partOK
  apply CloudAdaptive.good_cons HistoricalPart0692.partOK
  apply CloudAdaptive.good_cons HistoricalPart0693.partOK
  apply CloudAdaptive.good_cons HistoricalPart0694.partOK
  apply CloudAdaptive.good_cons HistoricalPart0695.partOK
  apply CloudAdaptive.good_cons HistoricalPart0696.partOK
  apply CloudAdaptive.good_cons HistoricalPart0697.partOK
  apply CloudAdaptive.good_cons HistoricalPart0698.partOK
  apply CloudAdaptive.good_cons HistoricalPart0699.partOK
  apply CloudAdaptive.good_cons HistoricalPart0700.partOK
  apply CloudAdaptive.good_cons HistoricalPart0701.partOK
  apply CloudAdaptive.good_cons HistoricalPart0702.partOK
  apply CloudAdaptive.good_cons HistoricalPart0703.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0043
