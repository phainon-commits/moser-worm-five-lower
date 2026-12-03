import Cloud.Route.Crop.HistoricalPart0848
import Cloud.Route.Crop.HistoricalPart0849
import Cloud.Route.Crop.HistoricalPart0850
import Cloud.Route.Crop.HistoricalPart0851
import Cloud.Route.Crop.HistoricalPart0852
import Cloud.Route.Crop.HistoricalPart0853
import Cloud.Route.Crop.HistoricalPart0854
import Cloud.Route.Crop.HistoricalPart0855
import Cloud.Route.Crop.HistoricalPart0856
import Cloud.Route.Crop.HistoricalPart0857
import Cloud.Route.Crop.HistoricalPart0858
import Cloud.Route.Crop.HistoricalPart0859
import Cloud.Route.Crop.HistoricalPart0860
import Cloud.Route.Crop.HistoricalPart0861
import Cloud.Route.Crop.HistoricalPart0862
import Cloud.Route.Crop.HistoricalPart0863
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0053
theorem good : CloudAdaptive.Good mixedView stationaryView [848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863] := by
  apply CloudAdaptive.good_cons HistoricalPart0848.partOK
  apply CloudAdaptive.good_cons HistoricalPart0849.partOK
  apply CloudAdaptive.good_cons HistoricalPart0850.partOK
  apply CloudAdaptive.good_cons HistoricalPart0851.partOK
  apply CloudAdaptive.good_cons HistoricalPart0852.partOK
  apply CloudAdaptive.good_cons HistoricalPart0853.partOK
  apply CloudAdaptive.good_cons HistoricalPart0854.partOK
  apply CloudAdaptive.good_cons HistoricalPart0855.partOK
  apply CloudAdaptive.good_cons HistoricalPart0856.partOK
  apply CloudAdaptive.good_cons HistoricalPart0857.partOK
  apply CloudAdaptive.good_cons HistoricalPart0858.partOK
  apply CloudAdaptive.good_cons HistoricalPart0859.partOK
  apply CloudAdaptive.good_cons HistoricalPart0860.partOK
  apply CloudAdaptive.good_cons HistoricalPart0861.partOK
  apply CloudAdaptive.good_cons HistoricalPart0862.partOK
  apply CloudAdaptive.good_cons HistoricalPart0863.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0053
